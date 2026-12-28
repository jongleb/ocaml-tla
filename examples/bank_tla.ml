module[@tla.model] Model = struct
  include Bank

  let[@tla.invariant] non_negative s =
    balance s >= 0
end
