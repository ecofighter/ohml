open! Base

type slot = int
type atom = Aslot of slot | Aint of int | Abool of bool

type template = {
  body : Syntax.Core.term;
  binders : slot array;
  holes : atom array;
  captured : (string * slot) array;
}

type simple =
  | Satom of atom
  | Sbinop of Syntax.Core.binop * atom * atom
  | Sunop of Syntax.Core.unop * atom
  | Sclosure of block * slot array
  | Sarray_new of atom * atom
  | Sarray_get of atom * atom
  | Sarray_set of atom * atom * atom
  | Sarray_length of atom
  | Sarray_lit of atom array
  | Sarray_split of atom * atom
  | Sarray_merge of atom * atom
  | Stuple of atom array
  | Stuple_proj of atom * int
  | Sfresh of string
  | Squote of string * template
  | Sinit of crossing
  | Smkgen of string * Ty.Transition.direction * atom
  | Sgen_value of atom

and crossing = {
  cls : string;
  rhs : atom;
  var : string;
  var_slot : slot;
  continuation : template;
}

and code =
  | Ret of atom
  | Let_simple of slot * simple * code
  | Let_app of slot * atom * atom * code
  | Let_rec_closure of slot * block * slot array * code
  | Tail_app of atom * atom
  | If of atom * code * code
  | Open of slot * atom * code
  | Dispatch of slot * atom * code

and block = { n_slots : int; body : code }

(* Blocks are owned by the instructions and values that refer to them, so a
   block nothing refers to any more is collected. Opening a code value compiles
   at run time, so this is on the hot path: the count that tests use to see that
   running a program does not accumulate compiled code is kept only while
   [count_live_blocks] runs, each run with a counter of its own so that blocks
   of an earlier run collected later do not disturb it. *)
let counting : int ref option ref = ref None

let make_block ~n_slots body =
  let blk = { n_slots; body } in
  (match !counting with
  | None -> ()
  | Some live ->
      Int.incr live;
      Stdlib.Gc.finalise (fun _ -> Int.decr live) blk);
  blk

let count_live_blocks f =
  let live = ref 0 in
  counting := Some live;
  Exn.protect
    ~f:(fun () ->
      let result = f () in
      Stdlib.Gc.full_major ();
      let n = !live in
      ignore (Sys.opaque_identity result : 'a);
      (result, n))
    ~finally:(fun () -> counting := None)

type program = { entry : block }
