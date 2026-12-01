import SingularPerturbation.SecondOrder.Rev128SecQ1BarRayTaylor

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularSideSolver DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.SideJets ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
theorem q1FixedBase_peano3_of {D : Pieces} {side : Side} {σ ξ t p : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hO : ContDiffOn ℝ 1 (Function.uncurry (D.outer2 side)) (sideDomain P side))
    (hμ : ContDiffOn ℝ 1 (Function.uncurry (D.mu side)) (sideDomain P side))
    (hξ : ξ ∈ layerDomain side) :
    let e := outer φm φp side (P.x0 t) t
    let h := sideDx P side (outer φm φp side) t (P.x0 t)
    let j := sideDx2 P side (outer φm φp side) t (P.x0 t)
    let j3 := derivWithin (sideDx2 P side (outer φm φp side) t) (sideInterval P side t) (P.x0 t)
    let w := regular1 P φm φp E side (P.x0 t) t
    let z := sideDx P side (regular1 P φm φp E side) t (P.x0 t)
    let z2 := sideDx2 P side (regular1 P φm φp E side) t (P.x0 t)
    let v := D.outer2 side (P.x0 t) t
    let m := D.mu side (P.x0 t) t
    let vx := sideDx P side (D.outer2 side) t (P.x0 t) + σ * sideDx P side (D.mu side) t (P.x0 t)
    let Z2 := D.Q2 side ξ t p + σ * D.q0 side ξ t p
    let B1 := ξ * h + w + D.Q1 side ξ t p
    let B2 := (2 : ℝ)⁻¹ * ξ ^ 2 * j + ξ * z + v + σ * m + Z2
    let B3 := ξ * vx + (1 / 2 : ℝ) * ξ ^ 2 * z2 + (1 / 6 : ℝ) * ξ ^ 3 * j3
    Tendsto (fun s => (q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E)
      D side σ s ξ t p - polyV (e + D.Q0 side ξ t p) B1 B2 B3 s) / s ^ 3) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let e := outer φm φp side (P.x0 t) t
  let h := sideDx P side (outer φm φp side) t (P.x0 t)
  let j := sideDx2 P side (outer φm φp side) t (P.x0 t)
  let j3 := derivWithin (sideDx2 P side (outer φm φp side) t) (sideInterval P side t) (P.x0 t)
  let w := regular1 P φm φp E side (P.x0 t) t
  let z := sideDx P side (regular1 P φm φp E side) t (P.x0 t)
  let z2 := sideDx2 P side (regular1 P φm φp E side) t (P.x0 t)
  let v := D.outer2 side (P.x0 t) t
  let m := D.mu side (P.x0 t) t
  let vx := sideDx P side (D.outer2 side) t (P.x0 t) + σ * sideDx P side (D.mu side) t (P.x0 t)
  let Z2 := D.Q2 side ξ t p + σ * D.q0 side ξ t p
  let B1 := ξ * h + w + D.Q1 side ξ t p
  let B2 := (2 : ℝ)⁻¹ * ξ ^ 2 * j + ξ * z + v + σ * m + Z2
  let B3 := ξ * vx + (1 / 2 : ℝ) * ξ ^ 2 * z2 + (1 / 6 : ℝ) * ξ ^ 3 * j3
  have hφ := side_ray_taylor (F := outer φm φp side) (t := t) (n := 3) i
    (slice_contDiffOn (outer_contDiffOn_three i side)) hξ
  have h1 := side_ray_taylor (F := regular1 P φm φp E side) (t := t) (n := 2) i
    (regular1_slice_contDiffOn_two i side t) hξ
  have h2 := side_ray_taylor (F := D.outer2 side) (t := t) (n := 1) i (slice_contDiffOn hO) hξ
  have hμ1 := side_ray_taylor (F := D.mu side) (t := t) (n := 1) i (slice_contDiffOn hμ) hξ
  rw [show (fun s => (outer φm φp side (P.x0 t + s * ξ) t -
      taylorWithinEval (fun y => outer φm φp side y t) 3 (sideInterval P side t) (P.x0 t)
        (P.x0 t + s * ξ)) / s ^ 3) = (fun s => (outer φm φp side (P.x0 t + s * ξ) t -
      (e + s * (ξ * h) + s ^ 2 * ((2 : ℝ)⁻¹ * ξ ^ 2 * j) +
        s ^ 3 * ((1 / 6 : ℝ) * ξ ^ 3 * j3))) / s ^ 3) from by
    funext s
    rw [taylor_three_eval, iteratedDerivWithin_one, iterated_side_two, iterated_side_three]
    simp only [e, h, j, j3, sideDx]
    ring] at hφ
  rw [show (fun s => (regular1 P φm φp E side (P.x0 t + s * ξ) t -
      taylorWithinEval (fun y => regular1 P φm φp E side y t) 2 (sideInterval P side t) (P.x0 t)
        (P.x0 t + s * ξ)) / s ^ 2) = (fun s => (regular1 P φm φp E side (P.x0 t + s * ξ) t -
      (w + s * (ξ * z) + s ^ 2 * ((2 : ℝ)⁻¹ * ξ ^ 2 * z2))) / s ^ 2) from by
    funext s
    rw [taylor_two_eval, iteratedDerivWithin_one, iterated_side_two]
    simp only [w, z, z2, sideDx]
    ring] at h1
  simp only [pow_one] at h2 hμ1
  rw [show (fun s => (D.outer2 side (P.x0 t + s * ξ) t -
      taylorWithinEval (fun y => D.outer2 side y t) 1 (sideInterval P side t) (P.x0 t)
        (P.x0 t + s * ξ)) / s) = (fun s => (D.outer2 side (P.x0 t + s * ξ) t -
      (v + s * (ξ * sideDx P side (D.outer2 side) t (P.x0 t)))) / s) from by
    funext s
    rw [taylor_one_eval, iteratedDerivWithin_one]
    simp only [v, sideDx]
    ring] at h2
  rw [show (fun s => (D.mu side (P.x0 t + s * ξ) t -
      taylorWithinEval (fun y => D.mu side y t) 1 (sideInterval P side t) (P.x0 t)
        (P.x0 t + s * ξ)) / s) = (fun s => (D.mu side (P.x0 t + s * ξ) t -
      (m + s * (ξ * sideDx P side (D.mu side) t (P.x0 t)))) / s) from by
    funext s
    rw [taylor_one_eval, iteratedDerivWithin_one]
    simp only [m, sideDx]
    ring] at hμ1
  have H := (hφ.add h1).add h2 |>.add (hμ1.const_mul σ)
  have H0 := H
  simp only [mul_zero, add_zero] at H0
  dsimp only
  refine H0.congr' ?_
  filter_upwards [eventually_ne_zero_gt] with s hs
  simp only [q1FixedBase, outerBarrierBase, regPoly, polyV,
    e, h, j, j3, w, z, z2, v, m]
  field_simp [hs]
  ring
end Rev128SecondOrderBarrier
