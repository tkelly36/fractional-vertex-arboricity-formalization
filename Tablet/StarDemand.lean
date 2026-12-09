import Tablet.Preamble

-- [TABLET NODE: StarDemand]
noncomputable def StarDemand {V : Type*} (c : V) (L O : Set V)
    (exceptional : Prop) (v : V) : ℚ :=
-- BODY
  open Classical in
  if v ∉ L then 0 else
    if v ∉ O then 1 else
      if v = c then (if exceptional then 1 else 6 / 7) else
        if exceptional ∧ c ∈ O then 0 else 1 / 7
