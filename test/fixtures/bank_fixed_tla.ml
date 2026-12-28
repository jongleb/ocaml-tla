module[@tla.model] Model = struct
  include Bank_fixed

  let[@tla.invariant] non_negative s =
    balance s >= 0
end
