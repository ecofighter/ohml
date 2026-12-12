let counter = ref 0

let next () =
  let n = !counter in
  counter := n + 1;
  n

let fresh base = Printf.sprintf "%s_%d" base (next ())

let fresh_reserved base =
  (* Stripping a previous reserved suffix keeps renamed names short; the
     counter alone already guarantees distinctness. *)
  let stem =
    match String.index_opt base '#' with
    | Some i -> String.sub base 0 i
    | None -> base
  in
  Printf.sprintf "%s#%d" stem (next ())

let reset () = counter := 0
