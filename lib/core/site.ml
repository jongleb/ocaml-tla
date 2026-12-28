type kind = Assertion | Range
type t = { tag : string; kind : kind; owner : string; span : Span.t }
