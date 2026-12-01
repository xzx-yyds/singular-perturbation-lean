import SingularPerturbation.ClosedSideTaylor
import SingularPerturbation.SecondOrder.Rev128SecQ1BarCurve3

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularSideSolver DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.SideJets ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
theorem side_ray_taylor {F : Field} {side : Side} {t ξ : ℝ} {n : ℕ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hF : ContDiffOn ℝ n (fun y => F y t) (sideInterval P side t))
    (hξ : ξ ∈ layerDomain side) :
    Tendsto (fun s => (F (P.x0 t + s * ξ) t -
      taylorWithinEval (fun y => F y t) n (sideInterval P side t) (P.x0 t)
        (P.x0 t + s * ξ)) / s ^ n) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hX : P.x0 t ∈ sideInterval P side t :=
    x0_mem_sideInterval (i.toInputs.h.geometry.interface_inside t)
  have hT := Real.taylor_tendsto (f := fun y => F y t) (x₀ := P.x0 t) (n := n)
    (sideInterval_convex (P := P) side t) hX hF
  have hray := tendsto_ray_sideInterval (P := P) (side := side) (t := t) (ξ := ξ) i hξ
  have H := hT.comp hray
  rcases lt_trichotomy ξ 0 with hneg | hz | hpos
  · have hξne : ξ ≠ 0 := ne_of_lt hneg
    have H' := H.const_mul (ξ ^ n)
    have H'' : Tendsto (fun s => ξ ^ n *
        ((F (P.x0 t + s * ξ) t - taylorWithinEval (fun y => F y t) n (sideInterval P side t)
          (P.x0 t) (P.x0 t + s * ξ)) / (P.x0 t + s * ξ - P.x0 t) ^ n))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by simpa using H'
    refine H''.congr' ?_
    filter_upwards [eventually_ne_zero_gt] with s hs
    field_simp
    ring
  · subst ξ
    simp only [mul_zero, add_zero, taylorWithinEval_self, sub_self, zero_div]
    exact tendsto_const_nhds
  · have hξne : ξ ≠ 0 := ne_of_gt hpos
    have H' := H.const_mul (ξ ^ n)
    have H'' : Tendsto (fun s => ξ ^ n *
        ((F (P.x0 t + s * ξ) t - taylorWithinEval (fun y => F y t) n (sideInterval P side t)
          (P.x0 t) (P.x0 t + s * ξ)) / (P.x0 t + s * ξ - P.x0 t) ^ n))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by simpa using H'
    refine H''.congr' ?_
    filter_upwards [eventually_ne_zero_gt] with s hs
    field_simp
    ring
theorem iterated_side_two {F : Field} {side : Side} {t x : ℝ} :
    iteratedDerivWithin 2 (fun y => F y t) (sideInterval P side t) x = sideDx2 P side F t x := by
  rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  rfl
theorem iterated_side_three {F : Field} {side : Side} {t x : ℝ} :
    iteratedDerivWithin 3 (fun y => F y t) (sideInterval P side t) x =
      derivWithin (sideDx2 P side F t) (sideInterval P side t) x := by
  rw [iteratedDerivWithin_succ]
  apply derivWithin_congr
  · intro y hy
    exact iterated_side_two
  · exact iterated_side_two
theorem regular1_slice_contDiffOn_two (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (side : Side) (t : ℝ) :
    ContDiffOn ℝ 2 (fun y => regular1 P φm φp E side y t) (sideInterval P side t) := by
  have h1 := slice_contDiffOn (t := t) (regular1_contDiffOn_one_closed (side := side) i)
  have hs := sideInterval_uniqueDiff i.toInputs.h.geometry.interface_inside side t
  apply (contDiffOn_succ_iff_derivWithin (n := 1) hs).mpr
  refine ⟨h1.differentiableOn (by norm_num), by simp, ?_⟩
  convert sideDx_contDiffOn_one_regular1 i using 1
  rfl
end Rev128SecondOrderBarrier
