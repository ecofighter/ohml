open! Base

type t = {
  term_l2r : string Map.M(String).t;
  term_r2l : string Map.M(String).t;
  trans_l2r : string Map.M(String).t;
  trans_r2l : string Map.M(String).t;
}

let empty =
  {
    term_l2r = Map.empty (module String);
    term_r2l = Map.empty (module String);
    trans_l2r = Map.empty (module String);
    trans_r2l = Map.empty (module String);
  }

let extend_term ~left ~right bij =
  match Map.find bij.term_l2r left with
  | Some existing when not (String.equal existing right) -> None
  | _ -> (
      match Map.find bij.term_r2l right with
      | Some existing when not (String.equal existing left) -> None
      | _ ->
          Some
            {
              bij with
              term_l2r = Map.set bij.term_l2r ~key:left ~data:right;
              term_r2l = Map.set bij.term_r2l ~key:right ~data:left;
            })

let extend_trans ~left ~right bij =
  match Map.find bij.trans_l2r left with
  | Some existing when not (String.equal existing right) -> None
  | _ -> (
      match Map.find bij.trans_r2l right with
      | Some existing when not (String.equal existing left) -> None
      | _ ->
          Some
            {
              bij with
              trans_l2r = Map.set bij.trans_l2r ~key:left ~data:right;
              trans_r2l = Map.set bij.trans_r2l ~key:right ~data:left;
            })

let check_term ~left ~right bij =
  match Map.find bij.term_l2r left with
  | Some mapped -> String.equal mapped right
  | None -> (
      (* A free [left] may only match a free [right] of the same name. *)
      match Map.find bij.term_r2l right with
      | Some _ -> false
      | None -> String.equal left right)

let check_trans ~left ~right bij =
  match Map.find bij.trans_l2r left with
  | Some mapped -> String.equal mapped right
  | None -> (
      match Map.find bij.trans_r2l right with
      | Some _ -> false
      | None -> String.equal left right)
