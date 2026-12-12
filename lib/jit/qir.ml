open! Base

type gate1 = GateH | GateX | GateY | GateZ [@@deriving equal]
type gate2 = GateCNOT | GateSWAP [@@deriving equal]
type gate3 = GateToffoli [@@deriving equal]
