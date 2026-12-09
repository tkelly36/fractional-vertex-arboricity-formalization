import Tablet.Preamble

-- [TABLET NODE: PathDemand]
noncomputable def PathDemand {V : Type*} (c : V) (L O : Set V)
    (exceptional : Prop) (v : V) : ℚ :=
-- BODY
  open Classical in
  if v ∉ L then 0 else
    if v = c then
      if exceptional then 0 else if v ∈ O then 2 / 5 else 4 / 5
    else
      if exceptional ∨ v ∉ O then 1 else 3 / 5
