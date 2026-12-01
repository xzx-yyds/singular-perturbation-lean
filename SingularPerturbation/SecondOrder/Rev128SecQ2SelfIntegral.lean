import SingularPerturbation.SecondOrder.Rev128SecQ1FreeRegular
import SingularPerturbation.SecondOrder.Rev128SecQ2CandEq

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Rev128SecondOrderBarrier
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
theorem selfIntegral_eq_fst_mul {H' : Type*} (f : ℝ → H' → ℝ) (z : ℝ × H') :
    (∫ s in (0 : ℝ)..z.1, f s z.2) = z.1 * ∫ σ in (0 : ℝ)..1, f (σ * z.1) z.2 := by
  have h := intervalIntegral.smul_integral_comp_mul_right (f := fun s => f s z.2)
    (a := (0 : ℝ)) (b := 1) (c := z.1)
  rw [zero_mul, one_mul] at h
  simpa only [smul_eq_mul] using h.symm
theorem contDiffAt_section_of_contDiffWithinAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ∞ω} {g : ℝ × H → F} {J : Set ℝ} {U : Set H}
    {s : ℝ} {w : H} (h : ContDiffWithinAt ℝ n g (J ×ˢ U) (s, w)) (hs : s ∈ J) (hU : U ∈ 𝓝 w) :
    ContDiffAt ℝ n (fun u : H => g (s, u)) w := by
  have hg : ContDiffWithinAt ℝ n (fun u : H => (s, u)) U w :=
    (contDiffWithinAt_const (c := s)).prodMk contDiffWithinAt_id
  exact (h.comp w hg (fun u hu => ⟨hs, hu⟩)).contDiffAt hU
end Rev128SecondOrderBarrier
