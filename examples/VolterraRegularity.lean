import SingularPerturbation.Analysis.NonlinearVolterra

open Set Filter MeasureTheory
open scoped Interval Topology
open SingularPerturbation.Volterra
open SingularPerturbation.Parametric

namespace Examples.VolterraRegularity

/-- Consume the linear engine with real-pair parameters and operator-valued solutions. -/
theorem check_banach (r i : ℕ) {R M A : ℝ} {U : Set (ℝ × ℝ)}
    {K : ℝ × (ℝ × ℝ) → ℝ} {g : ℝ × (ℝ × ℝ) → ((ℝ × ℝ) →L[ℝ] ℝ)}
    (hR : 0 < R) (hU : IsOpen U) (hK : ContDiffOn ℝ r K (Icc 0 R ×ˢ U))
    (hg : ContDiffOn ℝ r g (Icc 0 R ×ˢ U)) {t : ℝ × ℝ} (ht : t ∈ U) {y : ℝ} (hy : y ∈ Icc 0 R)
    (hM : ∀ z ∈ Icc 0 R, ‖K (z,t)‖ ≤ M) (hA : ∀ z ∈ Icc 0 R, ‖g (z,t)‖ ≤ A) :
    ContDiffOn ℝ r (linearVolterraSol K g) (Icc 0 R ×ˢ U) ∧
    linearVolterraSol K g (y,t) = g (y,t) + volterraOp K (linearVolterraSol K g) (y,t) ∧
    ‖linearVolterraSol K g (y,t)‖ ≤ A * Real.exp (M*y) ∧
    ‖volterraIter K i g (y,t)‖ ≤ A * (M*y)^i / (i.factorial : ℝ) ∧
    ∀ v : ℝ → ((ℝ × ℝ) →L[ℝ] ℝ), ContinuousOn v (Icc 0 R) →
      (∀ z ∈ Icc 0 R, v z = g (z,t) + ∫ x in (0:ℝ)..z, K (x,t) • v x) →
      v y = linearVolterraSol K g (y,t) :=
  ⟨contDiffOn_linearVolterraSol r hR hU hK hg,
   linearVolterraSol_equation hK.continuousOn hg.continuousOn ht hy,
   norm_linearVolterraSol_le hK.continuousOn hg.continuousOn ht hy hM hA,
   norm_volterraIter_le hK.continuousOn hg.continuousOn ht hy hM hA i,
   fun _ hv he => linearVolterraSol_unique hK.continuousOn hg.continuousOn ht hv he hy⟩

theorem check_gronwall_unit {φ : ℝ → ℝ} (hc : ContinuousOn φ (Icc 0 1))
    (h : ∀ x ∈ Icc 0 1, φ x ≤ 2 + 3 * ∫ z in (0:ℝ)..x, φ z) : φ 1 ≤ 2 * Real.exp 3 := by
  simpa using gronwall_integral hc (M := 3) (by norm_num) h (right_mem_Icc.mpr zero_le_one)

end Examples.VolterraRegularity
