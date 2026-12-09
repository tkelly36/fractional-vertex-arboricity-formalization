import Tablet.Preamble

-- [TABLET NODE: FractionalArborization]
def FractionalArborization {V : Type*} (G : SimpleGraph V) (k : ℝ) : Prop :=
-- BODY
  ∃ φ : V → Set ℝ,
    (∀ v, MeasureTheory.NullMeasurableSet (φ v) MeasureTheory.volume ∧
      MeasureTheory.volume (φ v) = 1 ∧ φ v ⊆ Set.Ioo 0 k) ∧
    ∀ a : ℝ, (G.induce {v | a ∈ φ v}).IsAcyclic
