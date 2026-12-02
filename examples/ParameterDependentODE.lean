import SingularPerturbation.Analysis.LinearODE

open Set Filter MeasureTheory
open scoped Interval Topology
open SingularPerturbation.Parametric

namespace Examples.ParameterDependentODE

theorem check_upper_real (r : ℕ) {R : ℝ} {U : Set ℝ} {g : ℝ × ℝ → ℝ}
    (hR : 0 < R) (hU : IsOpen U) (hg : ContDiffOn ℝ r g (Icc 0 R ×ˢ U)) :
    ContDiffOn ℝ r (upperIntegral g) (Icc 0 R ×ˢ U) := contDiffOn_upperIntegral r hR hU hg

theorem check_upper_real_pair (r : ℕ) {R : ℝ} {U : Set (ℝ × ℝ)} {g : ℝ × (ℝ × ℝ) → ℝ}
    (hR : 0 < R) (hU : IsOpen U) (hg : ContDiffOn ℝ r g (Icc 0 R ×ˢ U)) :
    ContDiffOn ℝ r (upperIntegral g) (Icc 0 R ×ˢ U) := contDiffOn_upperIntegral r hR hU hg

theorem check_fixed_real_pair (k : ℕ) {U : Set (ℝ × ℝ)} {g : ℝ × (ℝ × ℝ) → ℝ}
    (hU : IsOpen U) (hg : ContDiffOn ℝ k g (Icc 0 1 ×ˢ U)) {p : ℝ × ℝ} (hp : p ∈ U) :
    iteratedFDerivWithin ℝ k (fun q => ∫ z in (0 : ℝ)..1, g (z,q)) U p =
      ∫ z in (0 : ℝ)..1, iteratedFDerivWithin ℝ k (fun q => g (z,q)) U p :=
  iteratedFDerivWithin_fixedIntegral k zero_lt_one (right_mem_Icc.2 zero_le_one) hU hg hp

theorem check_chart_relative {a : ℝ → ℝ} {b : ℝ} (ha : ContDiff ℝ 1 a)
    (hn : ∀ t, a t-b ≠ 0) : UniqueDiffOn ℝ (closedSide a b) := uniqueDiffOn_closedSide ha hn

theorem check_linear_solution_slope (r : ℕ) {a d : ℝ → ℝ} {b : ℝ} {A W h : ℝ × ℝ → ℝ}
    (ha : ContDiff ℝ r a) (hn : ∀ t, a t-b ≠ 0)
    (hA : ContDiffOn ℝ r A (closedSide a b)) (hW : ContDiffOn ℝ r W (closedSide a b))
    (hh : ContDiffOn ℝ r h (closedSide a b)) (hd : ContDiff ℝ r d)
    (hAn : ∀ p ∈ closedSide a b, A p ≠ 0) :
    ContDiffOn ℝ r (linearSideSolution a b A W h d) (closedSide a b) ∧
      ContDiffOn ℝ r (linearSideSlope a b A W h d) (closedSide a b) :=
  ⟨contDiffOn_linearSideSolution r ha hn hA hW hh hd hAn,
   contDiffOn_linearSideSlope r ha hn hA hW hh hd hAn⟩

/-- The solution of `v' = (x + t) v + t` with initial value `sin t`
is jointly twice continuously differentiable up to the ends of `[0,1]`. -/
example : ContDiffOn ℝ 2
    (factorSolution (fun p : ℝ × ℝ => p.1 + p.2) Prod.snd Real.sin)
    (Icc 0 1 ×ˢ univ) :=
  contDiffOn_factorSolution 2 zero_lt_one isOpen_univ
    (contDiff_fst.add contDiff_snd).contDiffOn contDiff_snd.contDiffOn Real.contDiff_sin.contDiffOn

end Examples.ParameterDependentODE
