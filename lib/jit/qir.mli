(** Terminal-stage gate vocabulary consumed by the JIT backend. Kept separate
    from the {!Syntax.Core} gate types so the backend does not depend on the
    source syntax. *)

type gate1 = GateH | GateX | GateY | GateZ

val equal_gate1 : gate1 -> gate1 -> bool

type gate2 = GateCNOT | GateSWAP

val equal_gate2 : gate2 -> gate2 -> bool

type gate3 = GateToffoli

val equal_gate3 : gate3 -> gate3 -> bool
