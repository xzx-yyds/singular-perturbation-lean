import SingularPerturbation.SecondOrder.Rev128SecQ2Time

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularSideSolver
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.SideJets
open ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def directionT (side : Side) (F : Field) : ℝ × ℝ → ℝ :=
  fun p => direction (sideDomain P side) (Function.uncurry F) (0, 1) p
theorem directionT_contDiffOn {side : Side} {F : ℝ → ℝ → ℝ}
    (hud : UniqueDiffOn ℝ (sideDomain P side))
    (hF : ContDiffOn ℝ 2 (Function.uncurry F) (sideDomain P side)) :
    ContDiffOn ℝ 1 (directionT (P := P) side F) (sideDomain P side) :=
  direction_smooth hud hF (0, 1)
theorem sideDx_eq_deriv {F : ℝ → ℝ → ℝ} {side : Side} {t x : ℝ}
    (hx : x ∈ interior (sideInterval P side t)) :
    sideDx P side F t x = deriv (fun y => F y t) x := by
  have hnhds : sideInterval P side t ∈ 𝓝 x :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hx) interior_subset
  exact derivWithin_of_mem_nhds hnhds
theorem trace_deriv_eq {F : ℝ → ℝ → ℝ} {side : Side} {t : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (sideDomain P side)) :
    HasDerivAt (fun τ => F (P.x0 τ) τ)
      (deriv P.x0 t * sideDx P side F t (P.x0 t) + directionT (P := P) side F (P.x0 t, t)) t := by

  have hmem : (P.x0 t, t) ∈ sideDomain P side := by
    cases side with
    | minus => exact interface_mem_left i t
    | plus => exact interface_mem_right i t
  have hFd : HasFDerivWithinAt (Function.uncurry F) (fderivWithin ℝ (Function.uncurry F)
      (sideDomain P side) (P.x0 t, t)) (sideDomain P side) (P.x0 t, t) :=
    ((hF.differentiableOn (by norm_num)) _ hmem).hasFDerivWithinAt

  have hx0 : HasDerivAt P.x0 (deriv P.x0 t) t :=
    (i.toInputs.hx.differentiable (by norm_num) t).hasDerivAt
  let g : ℝ → ℝ × ℝ := fun τ => (P.x0 τ, τ)
  have hcurve : HasDerivAt g (deriv P.x0 t, 1) t := by
    have h2 : HasDerivAt (fun τ : ℝ => τ) (1 : ℝ) t := hasDerivAt_id t
    exact hx0.prodMk h2
  have hgt : g t = (P.x0 t, t) := rfl
  have hFdg : HasFDerivWithinAt (Function.uncurry F) (fderivWithin ℝ (Function.uncurry F)
      (sideDomain P side) (P.x0 t, t)) (sideDomain P side) (g t) := by
    rw [hgt]
    exact hFd
  have hmaps : MapsTo g univ (sideDomain P side) := by
    intro τ _
    exact (by
      cases side with
      | minus => exact interface_mem_left i τ
      | plus => exact interface_mem_right i τ)
  have hcompW := hFdg.comp_hasDerivWithinAt_of_eq (f := g) t hcurve.hasDerivWithinAt hmaps (by rfl)
  have hcomp : HasDerivAt (fun τ => Function.uncurry F (g τ))
      ((fderivWithin ℝ (Function.uncurry F) (sideDomain P side) (P.x0 t, t)) (deriv P.x0 t, 1)) t :=
    hasDerivWithinAt_univ.mp hcompW

  have ht0 : (fderivWithin ℝ (Function.uncurry F) (sideDomain P side) (P.x0 t, t)) (0, 1)
      = directionT (P := P) side F (P.x0 t, t) := rfl

  have hs1 : (fderivWithin ℝ (Function.uncurry F) (sideDomain P side) (P.x0 t, t)) (1, 0)
      = sideDx P side F t (P.x0 t) := by

    have hcurveY : HasDerivWithinAt (fun y : ℝ => (y, t)) ((1, 0) : ℝ × ℝ)
        (sideInterval P side t) (P.x0 t) := by
      have h : HasDerivAt (fun y : ℝ => (y, t)) ((1, 0) : ℝ × ℝ) (P.x0 t) := by
        simpa using (hasDerivAt_id (P.x0 t)).prodMk (hasDerivAt_const (c := t) (P.x0 t))
      exact h.hasDerivWithinAt
    have hmapY : MapsTo (fun y : ℝ => (y, t)) (sideInterval P side t) (sideDomain P side) := by
      intro y hy
      have hmem' : y ∈ {y : ℝ | (y, t) ∈ sideDomain P side} := by
        rw [slice_set_eq_sideInterval (P := P) (side := side) t]
        exact hy
      exact hmem'
    have hc := hFd.comp_hasDerivWithinAt_of_eq (f := fun y : ℝ => (y, t)) (P.x0 t) hcurveY hmapY
      (by rfl : (P.x0 t, t) = (fun y : ℝ => (y, t)) (P.x0 t))

    have hgeo := i.toInputs.h.geometry.interface_inside t
    have hxmem : P.x0 t ∈ sideInterval P side t := by
      cases side with
      | minus => exact ⟨hgeo.1.le, le_rfl⟩
      | plus => exact ⟨le_rfl, hgeo.2.le⟩
    have hud := sideInterval_uniqueDiff i.toInputs.h.geometry.interface_inside side t
    have hval := hc.derivWithin (hud.uniqueDiffWithinAt hxmem)
    simpa only [sideDx, Function.comp_def, Function.uncurry_apply_pair] using hval.symm
  have hval : (fderivWithin ℝ (Function.uncurry F) (sideDomain P side) (P.x0 t, t))
      (deriv P.x0 t, 1)
      = deriv P.x0 t * sideDx P side F t (P.x0 t) + directionT (P := P) side F (P.x0 t, t) := by
    have hv : ((deriv P.x0 t, (1 : ℝ)) : ℝ × ℝ)
        = deriv P.x0 t • ((1, 0) : ℝ × ℝ) + ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    rw [hv, map_add, map_smul, smul_eq_mul, hs1, ht0]
  rw [hval] at hcomp
  simpa only [Function.uncurry_apply_pair, Function.comp_def, g] using hcomp
end Rev128SecondOrderBarrier
