import SingularPerturbation.MathlibBridge

namespace SingPertPilot.PeriodMap
open scoped NNReal
theorem fixed_iff_periodic {X : Type*} (T : ℝ≥0) (U : ℝ≥0 → X → X)
    (h0 : ∀ x, U 0 x = x) (restart : ∀ t x, U (t + T) x = U t (U T x)) (x : X) :
    Function.IsFixedPt (U T) x ↔ Function.Periodic (fun t => U t x) T := by
  constructor
  · intro hx t
    exact (restart t x).trans (congrArg (U t) hx)
  · intro h
    change U T x = x
    simpa [h0] using h 0
theorem existsUnique_of_contraction {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (T : ℝ≥0) (U : ℝ≥0 → X → X) (h0 : ∀ x, U 0 x = x)
    (restart : ∀ t x, U (t + T) x = U t (U T x)) {K : ℝ≥0} (hc : ContractingWith K (U T)) :
    ∃! x, Function.Periodic (fun t => U t x) T := by
  refine ⟨hc.fixedPoint (U T), (fixed_iff_periodic T U h0 restart _).mp hc.fixedPoint_isFixedPt, ?_⟩
  intro y hy
  exact hc.fixedPoint_unique ((fixed_iff_periodic T U h0 restart y).mpr hy)
end SingPertPilot.PeriodMap
