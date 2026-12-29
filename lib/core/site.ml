type kind = Assertion | Range | Items
type t = { tag : string; kind : kind; owner : string; span : Span.t }
