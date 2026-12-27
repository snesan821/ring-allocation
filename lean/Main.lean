import Stationary

namespace RingGap
noncomputable section
open Finset


/-- (A) for deterministic counts, physical times, and invariant laws. -/
theorem main : BoundA := by
  obtain ⟨C,hC,hu⟩ := nearRoot
  refine ⟨C,hC,?_⟩
  intro n _ hn
  refine ⟨hu n hn,?_,?_⟩
  · intro t ht
    refine poisson_bound _ (by positivity) (fun k => ?_) (hu n hn)
    rw [← chain_eq]
    exact Avg.ge _ gap_nonneg
  · intro μ h
    exact stationary_bound (h.elim id clock_iff.mp) gap gap_nonneg gap_shift (hu n hn)

end
end RingGap
