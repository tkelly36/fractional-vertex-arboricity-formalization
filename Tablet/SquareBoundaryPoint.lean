import Tablet.Preamble

-- [TABLET NODE: SquareBoundaryPoint]
noncomputable def SquareBoundaryPoint (r s : ℝ) : ℝ × ℝ :=
-- BODY
  if s < 2*r then (s-r,-r)
  else if s < 4*r then (r,s-3*r)
  else if s < 6*r then (5*r-s,r)
  else (-r,7*r-s)
