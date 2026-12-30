type kind = Assertion | Range | Items | Depth
type t = { tag : string; kind : kind; owner : string; span : Span.t }
