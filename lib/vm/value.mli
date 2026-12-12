open! Base

(** VM runtime values. Independent of [Semantics.Eval.value]; the test agreement
    harness relates the two. Closures hold their compiled block by reference
    plus a flat captured-value array (ZAM-style). Code is a term with a literal
    table ({!code}), translated to a block when it is opened at a classical
    frontier. The evaluator of quantum segments ({!Segment}) uses the same
    values, with functions of its own ([VLam]). *)

type t =
  | VInt of int
  | VBool of bool
  | VArray of t array
  | VTuple of t list
  | VClosure of { block : Instr.block; captured : t array }
  | VRecClosure of { block : Instr.block; mutable captured : t array }
  | VLam of { param : Syntax.Core.pattern; body : Syntax.Core.term; env : env }
      (** A function of a quantum segment: a λ and the whole environment it was
          made in (docs/design/vm.md, "Value model"). Only {!Segment} makes and
          applies these. *)
  | VQubits of {
      frontier : int;
          (** The quantum frontier the register belongs to: the (D-Init) that
              made it. *)
      nqubits : int;
      init : bool array;
      gates : Jit.Quantum_resolved.stmt list;
          (** reversed (head = most recent) *)
    }
  | VSym of string
      (** The name a binder of a quote being built got in this build: what a
          variable bound by that binder stands for while the escapes of the
          build are evaluated. It may only end up in code; meeting it at an
          evaluation position is an internal error. *)
  | VCode of { cls : string; code : code }
      (** ▶α[] c: the code value of a quote ((E-Quote)) *)
  | VInit of { cls : string; var : string; init : bool array; code : code }
      (** init γ. x = g [] in c ((E-Init)): [code] is the continuation, which
          binds [var] *)
  | VMeas of { cls : string; var : string; reg : t; code : code }
      (** meas δ. x = r [] in c ((E-Meas)) *)
  | VGen of { trans_var : string; dir : Ty.Transition.direction; value : t }
      (** A generator value Λα.v: [value] is the body, evaluated once when the
          [gen] was reached ((E-Gen)). The classifier is kept for display only;
          nothing reads it, so (E-InsR) is the identity. *)

and env = t Map.M(String).t

and code = {
  tm : Syntax.Core.term;
  lits : t Map.M(String).t;
  mutable translation : Instr.block option;
}
(** A code value: the term [tm], in which each name of [lits] stands for its
    value (a closed value captured by the code). [tm]'s other free names are
    those of binders of builds still in progress (open code); a code value that
    is opened has none. [translation] caches the block [tm] compiles to. *)

exception Wrong of string
(** An internal error: a state no rule covers ((w1)-(w6) of the semantics, or a
    broken invariant of the VM's code values). A well-typed program never raises
    it; [Errors.Runtime_error] is for the failures it can have. *)

val wrong : ('a, unit, string, 'b) format4 -> 'a
val to_string : t -> string
