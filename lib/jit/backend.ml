open! Base

let log_src = Logs.Src.create "jit.backend" ~doc:"JIT backend dispatch"

module Log = (val Logs.src_log log_src : Logs.LOG)

type t =
  | Internal
  | Openqasm of [ `Aer | `Ibmq ]
  | Custom of (Quantum_resolved.t -> init:bool array -> bool array)

exception Unknown_backend of string
exception Unknown_executor of string

let parse (s : string) : t =
  match String.split s ~on:':' with
  | [ "internal" ] -> Internal
  | [ "openqasm" ] -> Openqasm `Aer
  | [ "openqasm"; "aer" ] -> Openqasm `Aer
  | [ "openqasm"; "ibmq" ] -> Openqasm `Ibmq
  | [ "openqasm"; executor ] -> raise (Unknown_executor executor)
  | [ backend ] | [ backend; _ ] -> raise (Unknown_backend backend)
  | _ -> raise (Unknown_backend s)

let string_of : t -> string = function
  | Internal -> "internal"
  | Openqasm `Aer -> "openqasm:aer"
  | Openqasm `Ibmq -> "openqasm:ibmq"
  | Custom _ -> "<custom>"

let execute (backend : t) (resolved : Quantum_resolved.t) ~(init : bool array) :
    bool array =
  Log.debug (fun m -> m "Dispatching to backend: %s" (string_of backend));
  let result =
    match backend with
    | Internal -> Executors.Internal.execute resolved ~init
    | Openqasm `Aer -> Executors.Aer.execute resolved ~init
    | Openqasm `Ibmq -> failwith "IBM Q executor not yet implemented"
    | Custom f -> f resolved ~init
  in
  Log.debug (fun m ->
      m "Backend returned: [|%s|]"
        (Array.to_list result
        |> List.map ~f:(fun b -> if b then "true" else "false")
        |> String.concat ~sep:"; "));
  result
