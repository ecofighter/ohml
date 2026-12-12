(** Desugaring: lower {!Syntax.Surface} to {!Syntax.Core}.

    A pure syntactic pass. Sugar (the [Run] and [Region] block forms — [Region]
    expands to nested gen/quote with the auto let-init/let-meas forms, [Run] to
    [Dispatch]) is eliminated here, generating transition variables via
    {!Fresh.fresh_reserved}, which no source name can coincide with. The result
    contains only core constructs; every inferred [ty] slot is set to [None]
    (filled later by {!Typing.Elab.elaborate}). *)

exception Desugar_error of string
(** Raised when a surface program is structurally invalid, e.g. a type
    annotation contains a free transition variable. *)

val desugar : Surface.term -> Core.term
