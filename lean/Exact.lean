import SharpStationary

namespace RingGap

/-- The sharp second moment and both first-moment answers, each at fixed
counts, fixed physical times and for every invariant law. -/
def Exact : Prop := RootSquare ∧ Root

theorem exact_iff_stationary : Exact ↔ StationarySquare := by
  constructor
  · rintro ⟨⟨C,hC,h⟩,_⟩
    exact ⟨C,hC,fun n _ hn μ _ hμ => (h n hn).2.2 μ (.inl hμ)⟩
  · intro h
    have hs := rootSquare_of_stationary h
    exact ⟨hs,root_of_square hs⟩

/-- All six bounds with the process and laws from Statement and StatementA. -/
theorem ringExact : Exact := exact_iff_stationary.mpr sharpStationary

theorem exactSecondMoment : RootSquare := ringExact.1

/-- In particular, both first-moment questions on page 26 of v2. -/
theorem problem9_1 : Root := ringExact.2

end RingGap
