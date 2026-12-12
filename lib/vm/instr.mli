open! Base

type slot = int

(** Operand: a frame slot or an immediate literal. *)
type atom = Aslot of slot | Aint of int | Abool of bool

type template = {
  body : Syntax.Core.term;  (** at depth 1 *)
  binders : slot array;
      (** for each binder of [body], the slot holding the fresh name it gets in
          this build *)
  holes : atom array;
      (** for each escape at depth 1, the code value it evaluated to ((B-Esc1))
      *)
  captured : (string * slot) array;
      (** the free variables of the quote or crossing and their slots: a value,
          or the fresh name of a binder of an enclosing build *)
}
(** A quote body, or an init's continuation, compiled for building: the term
    itself, plus where the pieces of one build are found in the frame of the
    code that builds it. [binders] and [holes] are in build order (the order of
    (B-Cong), left to right), which is the order both the compiler and the
    assembly ({!Staging.assemble}) walk [body] in. *)

(** A value computation that never grows the control stack. *)
type simple =
  | Satom of atom
  | Sbinop of Syntax.Core.binop * atom * atom
  | Sunop of Syntax.Core.unop * atom
  | Sclosure of block * slot array  (** block, captured source slots *)
  | Sarray_new of atom * atom  (** size, init *)
  | Sarray_get of atom * atom  (** arr, idx *)
  | Sarray_set of atom * atom * atom  (** arr, idx, value *)
  | Sarray_length of atom
  | Sarray_lit of atom array
  | Sarray_split of atom * atom  (** arr, idx *)
  | Sarray_merge of atom * atom  (** arr1, arr2 *)
  | Stuple of atom array
  | Stuple_proj of atom * int
  | Sfresh of string
      (** a fresh symbolic name, from the given binder's name, for one build *)
  | Squote of string * template
      (** (E-Quote): the classifier, and the body to assemble *)
  | Sinit of crossing  (** (E-Init): the right-hand side is already evaluated *)
  | Smkgen of string * Ty.Transition.direction * atom
      (** classifier, world, the already evaluated body: the value Λα.v of
          (E-Gen) *)
  | Sgen_value of atom
      (** the [v] of a generator value Λα.v; (E-InsR), and the first half of
          (E-InsE) *)

and crossing = {
  cls : string;
  rhs : atom;
  var : string;  (** the variable the continuation binds, as written *)
  var_slot : slot;  (** the fresh name [var] gets in this build *)
  continuation : template;
}

(** Slot-resolved control tree for one block body. Compiled code runs at
    classical frontiers only: there is no instruction for a gate or a
    measurement, which are evaluated by {!Segment}. *)
and code =
  | Ret of atom
  | Let_simple of slot * simple * code
  | Let_app of slot * atom * atom * code  (** dst, fn, arg, continuation *)
  | Let_rec_closure of slot * block * slot array * code
      (** self_slot, block, captured source slots (may include self_slot),
          continuation *)
  | Tail_app of atom * atom  (** fn, arg *)
  | If of atom * code * code
  | Open of slot * atom * code
      (** dst, code value, k: translate a quote's code value (once per value)
          and run it; the second half of (E-InsE). *)
  | Dispatch of slot * atom * code
      (** dst, value, k: open layers until a ground value remains ((E-Disp)). *)

and block = private { n_slots : int; body : code }
(** Held by reference by the instructions and values that use it; there is no
    block table. *)

val make_block : n_slots:int -> code -> block
(** Every block is made here, so that {!count_live_blocks} can count it. *)

val count_live_blocks : (unit -> 'a) -> 'a * int
(** [count_live_blocks f] runs [f] and returns its result with the number of
    blocks made during [f] that are not collected after a full major collection,
    taken while the result is still held. For tests: outside it, making a block
    costs nothing more than the allocation. *)

type program = { entry : block }
