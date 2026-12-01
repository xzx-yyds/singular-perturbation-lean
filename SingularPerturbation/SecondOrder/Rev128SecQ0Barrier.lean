import SingularPerturbation.SecondOrder.Rev128SecMu
import SingularPerturbation.SecondOrder.Rev128SecQ1Both

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
open ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
open DiplomPhysical.Pullback.RegularSideSolver
open DiplomPhysical.FiniteInterval
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {Qm Qp : Field}
theorem familyP_Q0_zero_eq_one_minus (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ)
    {p : ℝ} (hp : p ∈ Ioo (φm (P.x0 t) t) (φp (P.x0 t) t)) :
    familyP (Q0cand P φm φp .minus) 0 t p = 1 := by
  have hc := famCoreM i t
  have hquot := familyP_minus_eq i t hp 0 (le_refl (0 : ℝ))
  rw [hquot]
  have hb := Q0cand_boundary i .minus t p hp.1 hp.2
  have harg : φm (P.x0 t) t + Q0cand P φm φp .minus 0 t p = p := by
    rw [hb]
    simp only [outer]
    ring
  rw [harg, div_self (ne_of_gt (hc.phi_pos ⟨hp.1, hp.2.le⟩))]
theorem familyP_Q0_zero_eq_one_plus (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ)
    {p : ℝ} (hp : p ∈ Ioo (φm (P.x0 t) t) (φp (P.x0 t) t)) :
    familyP (Q0cand P φm φp .plus) 0 t p = 1 := by
  show deriv (fun q => Q0cand P φm φp .plus 0 t q) p = 1
  have hev : (fun q => Q0cand P φm φp .plus 0 t q) =ᶠ[𝓝 p] (fun q => q - φp (P.x0 t) t) := by
    filter_upwards [Ioo_mem_nhds hp.1 hp.2] with q hq
    exact Q0cand_boundary i .plus t q hq.1 hq.2
  have h1 : HasDerivAt (fun q : ℝ => q - φp (P.x0 t) t) 1 p := by
    simpa using (hasDerivAt_id p).sub_const (φp (P.x0 t) t)
  rw [hev.deriv_eq, h1.deriv]
theorem familyP_Q0_zero_eq_one (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∀ side t p, φm (P.x0 t) t < p → p < φp (P.x0 t) t →
      familyP (Q0cand P φm φp side) 0 t p = 1 := by
  intro side t p hlo hhi
  cases side
  · exact familyP_Q0_zero_eq_one_minus i t ⟨hlo, hhi⟩
  · exact familyP_Q0_zero_eq_one_plus i t ⟨hlo, hhi⟩
noncomputable def q0cand (P : EquationData) (φm φp : Field) (E : ℝ) : Side → Family :=
  fun side ξ t p => - muSide P φm φp E side (P.x0 t) t * familyP (Q0cand P φm φp side) ξ t p
theorem q0cand_boundary (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∀ side t p, φm (P.x0 t) t < p → p < φp (P.x0 t) t →
      q0cand P φm φp E side 0 t p = -muSide P φm φp E side (P.x0 t) t := by
  intro side t p hlo hhi
  show - muSide P φm φp E side (P.x0 t) t * familyP (Q0cand P φm φp side) 0 t p
    = -muSide P φm φp E side (P.x0 t) t
  rw [familyP_Q0_zero_eq_one i side t p hlo hhi]
  ring
theorem layerCoef_hasDerivWithin_plus (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ)
    {p : ℝ} (hp : p ∈ Ioo (φm (P.x0 t) t) (φp (P.x0 t) t)) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    HasDerivWithinAt
      (fun z => P.Ap (φp (P.x0 t) t + Q0cand P φm φp .plus z t p) (P.x0 t) t 0)
      (derivWithin (fun y => P.Ap y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
        (φp (P.x0 t) t + Q0cand P φm φp .plus ξ t p)
        * familyXi (Ici 0) (Q0cand P φm φp .plus) ξ t p) (Ici 0) ξ := by
  have hc := famCoreP i t
  have hφ := rangeM i t
  have hφp := rangeP i t
  have hp' : (-p) ∈ Ioo (phiTrace P φm φp .plus t) (pmTrace P φm φp .plus t) := by
    simp only [phiTrace, pmTrace, traceP, traceM]
    exact ⟨by linarith [hp.2], by linarith [hp.1]⟩

  have hfam : famQ0 (famCoeff P .plus t) (phiTrace P φm φp .plus t) (pmTrace P φm φp .plus t)
      (-ξ) (-p) ∈ Ioc 0 (pmTrace P φm φp .plus t - phiTrace P φm φp .plus t) :=
    hc.famQ0_mem (p := -p) hp' (ξ := -ξ) (by linarith)
  have hpm : pmTrace P φm φp .plus t - phiTrace P φm φp .plus t
      = φp (P.x0 t) t - φm (P.x0 t) t := by
    simp only [pmTrace, phiTrace, traceP, traceM]
    ring
  rw [hpm] at hfam
  have hfamle : famQ0 (famCoeff P .plus t) (phiTrace P φm φp .plus t) (pmTrace P φm φp .plus t)
      (-ξ) (-p) ≤ (-p) - phiTrace P φm φp .plus t :=
    hc.famQ0_le (p := -p) hp' (ξ := -ξ) (by linarith)
  have hlow : -(φp (P.x0 t) t - φm (P.x0 t) t) < Q0cand P φm φp .plus ξ t p := by
    have h1 : Q0cand P φm φp .plus ξ t p
        = - famQ0 (famCoeff P .plus t) (phiTrace P φm φp .plus t)
            (pmTrace P φm φp .plus t) (-ξ) (-p) := rfl
    rw [h1]
    simp only [phiTrace, traceP] at hfamle ⊢
    linarith [hfamle, hp.1]
  have hneg : Q0cand P φm φp .plus ξ t p < 0 := by
    have h1 : Q0cand P φm φp .plus ξ t p
        = - famQ0 (famCoeff P .plus t) (phiTrace P φm φp .plus t)
            (pmTrace P φm φp .plus t) (-ξ) (-p) := rfl
    rw [h1]
    linarith [hfam.1]
  have huIoo : φp (P.x0 t) t + Q0cand P φm φp .plus ξ t p ∈ Ioo P.stateLo P.stateHi :=
    ⟨by linarith [hlow, hφ.1], by linarith [hneg, hφp.2]⟩

  have hderivA : HasDerivAt (fun y => P.Ap y (P.x0 t) t 0)
      (derivWithin (fun y => P.Ap y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
        (φp (P.x0 t) t + Q0cand P φm φp .plus ξ t p))
      (φp (P.x0 t) t + Q0cand P φm φp .plus ξ t p) := by
    have hcd := (sideSlice_contDiffOn i .plus t).contDiffAt (s := Icc P.stateLo P.stateHi)
      (Icc_mem_nhds huIoo.1 huIoo.2)
    have hd : DifferentiableAt ℝ (sideSlice P .plus t)
        (φp (P.x0 t) t + Q0cand P φm φp .plus ξ t p) := hcd.differentiableAt (by norm_num)
    have hmem : Icc P.stateLo P.stateHi ∈
        𝓝 (φp (P.x0 t) t + Q0cand P φm φp .plus ξ t p) := Icc_mem_nhds huIoo.1 huIoo.2
    have hval : deriv (sideSlice P .plus t) (φp (P.x0 t) t + Q0cand P φm φp .plus ξ t p)
        = derivWithin (fun y => P.Ap y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
            (φp (P.x0 t) t + Q0cand P φm φp .plus ξ t p) := by
      simp only [sideSlice]
      exact (derivWithin_of_mem_nhds hmem).symm
    have hd' : HasDerivAt (sideSlice P .plus t)
        (derivWithin (fun y => P.Ap y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
          (φp (P.x0 t) t + Q0cand P φm φp .plus ξ t p))
        (φp (P.x0 t) t + Q0cand P φm φp .plus ξ t p) := by
      have h := hd.hasDerivAt
      rwa [hval] at h
    simpa only [sideSlice] using hd'

  have hinner : HasDerivWithinAt
      (fun z => φp (P.x0 t) t + Q0cand P φm φp .plus z t p)
      (familyXi (Ici 0) (Q0cand P φm φp .plus) ξ t p) (Ici 0) ξ := by
    have hd := hc.famQ0_hasDerivAt (p := -p) hp' (ξ := -ξ) (by linarith)
    have hneg := hasDerivAt_neg_comp_neg hd
    have hval : Diplom.FF (famCoeff P .plus t) (phiTrace P φm φp .plus t)
        (phiTrace P φm φp .plus t + famQ0 (famCoeff P .plus t) (phiTrace P φm φp .plus t)
          (pmTrace P φm φp .plus t) (-ξ) (-p))
        = familyXi (Ici 0) (Q0cand P φm φp .plus) ξ t p := by
      rw [Q0cand_xi_plus i t hξ hp]
      rw [show famCoeff P .plus t = reflCoeff (sideCoeff P .plus t) from rfl,
        show phiTrace P φm φp .plus t = -(φp (P.x0 t) t) from rfl,
        FF_reflCoeff]
      simp only [pmTrace, traceM, Q0cand]
      ring
    have h0 : HasDerivWithinAt
        (fun z => -famQ0 (famCoeff P .plus t) (phiTrace P φm φp .plus t)
          (pmTrace P φm φp .plus t) (-z) (-p))
        (Diplom.FF (famCoeff P .plus t) (phiTrace P φm φp .plus t)
          (phiTrace P φm φp .plus t + famQ0 (famCoeff P .plus t) (phiTrace P φm φp .plus t)
            (pmTrace P φm φp .plus t) (-ξ) (-p))) (Ici 0) ξ := hneg.hasDerivWithinAt
    have hcont : HasDerivWithinAt
        (fun z => φp (P.x0 t) t + (-famQ0 (famCoeff P .plus t) (phiTrace P φm φp .plus t)
          (pmTrace P φm φp .plus t) (-z) (-p)))
        (Diplom.FF (famCoeff P .plus t) (phiTrace P φm φp .plus t)
          (phiTrace P φm φp .plus t + famQ0 (famCoeff P .plus t) (phiTrace P φm φp .plus t)
            (pmTrace P φm φp .plus t) (-ξ) (-p))) (Ici 0) ξ :=
      h0.const_add (φp (P.x0 t) t)
    rw [hval] at hcont
    simpa only [Q0cand, famCoeff, phiTrace, pmTrace, traceP, traceM] using hcont
  simpa only [Function.comp_def, sideSlice] using hderivA.comp_hasDerivWithinAt ξ hinner
theorem pDeriv_Q0_layerOp_plus (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ) {p : ℝ}
    (hp : p ∈ Ioo (φm (P.x0 t) t) (φp (P.x0 t) t)) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    layerOp (Ici 0)
      (fun z _ => P.Ap (φp (P.x0 t) t + Q0cand P φm φp .plus z t p) (P.x0 t) t 0)
      (fun z _ => derivWithin (fun y => P.Ap y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
        (φp (P.x0 t) t + Q0cand P φm φp .plus z t p)
        * familyXi (Ici 0) (Q0cand P φm φp .plus) z t p)
      (fun z _ => familyP (Q0cand P φm φp .plus) z t p) ξ 0 = 0 := by
  have hy := pDeriv_Q0_hasDerivWithin_plus i t hp hξ
  have hEq : ∀ z ∈ Ici (0 : ℝ),
      derivWithin (fun w => familyP (Q0cand P φm φp .plus) w t p) (Ici 0) z
        = P.Ap (φp (P.x0 t) t + Q0cand P φm φp .plus z t p) (P.x0 t) t 0
          * familyP (Q0cand P φm φp .plus) z t p := by
    intro z hz
    exact (pDeriv_Q0_hasDerivWithin_plus i t hp hz).derivWithin (uniqueDiffWithinAt_Ici_zero hz)
  have hAy := (layerCoef_hasDerivWithin_plus i t hp hξ).mul hy
  have h2 : HasDerivWithinAt
      (fun z => derivWithin (fun w => familyP (Q0cand P φm φp .plus) w t p) (Ici 0) z)
      (derivWithin (fun y => P.Ap y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
          (φp (P.x0 t) t + Q0cand P φm φp .plus ξ t p)
          * familyXi (Ici 0) (Q0cand P φm φp .plus) ξ t p
        * familyP (Q0cand P φm φp .plus) ξ t p
        + P.Ap (φp (P.x0 t) t + Q0cand P φm φp .plus ξ t p) (P.x0 t) t 0
          * (P.Ap (φp (P.x0 t) t + Q0cand P φm φp .plus ξ t p) (P.x0 t) t 0
            * familyP (Q0cand P φm φp .plus) ξ t p)) (Ici 0) ξ :=
    hAy.congr hEq (hEq ξ hξ)
  have hxi' : derivWithin (fun z => derivWithin (fun w => familyP (Q0cand P φm φp .plus) w t p)
        (Ici 0) z) (Ici 0) ξ
      = derivWithin (fun y => P.Ap y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
          (φp (P.x0 t) t + Q0cand P φm φp .plus ξ t p)
          * familyXi (Ici 0) (Q0cand P φm φp .plus) ξ t p
          * familyP (Q0cand P φm φp .plus) ξ t p
        + P.Ap (φp (P.x0 t) t + Q0cand P φm φp .plus ξ t p) (P.x0 t) t 0
          * (P.Ap (φp (P.x0 t) t + Q0cand P φm φp .plus ξ t p) (P.x0 t) t 0
            * familyP (Q0cand P φm φp .plus) ξ t p) :=
    h2.derivWithin (uniqueDiffWithinAt_Ici_zero hξ)
  have h1 : derivWithin (fun z => familyP (Q0cand P φm φp .plus) z t p) (Ici 0) ξ
      = P.Ap (φp (P.x0 t) t + Q0cand P φm φp .plus ξ t p) (P.x0 t) t 0
        * familyP (Q0cand P φm φp .plus) ξ t p :=
    hEq ξ hξ
  simp only [layerOp, xi2, xi2xi2]
  rw [hxi', h1]
  ring
theorem layerOp_q0_shape (J : Set ℝ) (a ax : ℝ → ℝ → ℝ) (side : Side) (t : ℝ) {p : ℝ} (ξ : ℝ) :
    layerOp J a ax (fun z s => q0cand P φm φp E side z s p) ξ t
      = -muSide P φm φp E side (P.x0 t) t
        * layerOp J a ax (fun z s => familyP (Q0cand P φm φp side) z s p) ξ t := by
  have hY : ∀ z, derivWithin (fun w => q0cand P φm φp E side w t p) J z
      = -muSide P φm φp E side (P.x0 t) t
        * derivWithin (fun w => familyP (Q0cand P φm φp side) w t p) J z := by
    intro z
    have hfun : (fun w => q0cand P φm φp E side w t p)
        = fun w => -muSide P φm φp E side (P.x0 t) t
            * familyP (Q0cand P φm φp side) w t p := by
      funext w
      rfl
    rw [hfun, derivWithin_const_mul_field]
  have hY' : ∀ z, derivWithin (fun y => derivWithin (fun w => q0cand P φm φp E side w t p) J y) J z
      = -muSide P φm φp E side (P.x0 t) t
        * derivWithin (fun y => derivWithin (fun w => familyP (Q0cand P φm φp side) w t p) J y) J z := by
    intro z
    have hinner : (fun y => derivWithin (fun w => q0cand P φm φp E side w t p) J y)
        = fun y => -muSide P φm φp E side (P.x0 t) t
            * derivWithin (fun w => familyP (Q0cand P φm φp side) w t p) J y :=
      funext hY
    rw [hinner, derivWithin_const_mul_field]
  have hval : q0cand P φm φp E side ξ t p
      = -muSide P φm φp E side (P.x0 t) t * familyP (Q0cand P φm φp side) ξ t p := rfl
  simp only [layerOp, xi2, xi2xi2]
  rw [hY' ξ, hY ξ, hval]
  ring
theorem layerLinearOp_q0 (i : SecondBarrierInputsSimple P φm φp p₀ E) (D : Pieces)
    (hQ0 : ∀ side, D.Q0 side = Q0cand P φm φp side) :
    ∀ side ξ t p, ξ ∈ layerDomain side → φm (P.x0 t) t < p → p < φp (P.x0 t) t →
      layerLinearOp P φm φp D side (q0cand P φm φp E side) ξ t p = 0 := by
  intro side ξ t p hξ hlo hhi
  have hp : p ∈ Ioo (φm (P.x0 t) t) (φp (P.x0 t) t) := ⟨hlo, hhi⟩
  rw [layerLinearOp_eq_layerOp]

  have hcoef : (fun ξ t => sideA P side (outer φm φp side (P.x0 t) t + D.Q0 side ξ t p)
        (P.x0 t) t 0)
      = (fun ξ t => sideA P side (outer φm φp side (P.x0 t) t
          + Q0cand P φm φp side ξ t p) (P.x0 t) t 0) := by
    funext ξ t
    rw [hQ0 side]
  have hcoefX : (fun ξ t => derivWithin (fun z => sideA P side z (P.x0 t) t 0)
        (Icc P.stateLo P.stateHi) (outer φm φp side (P.x0 t) t + D.Q0 side ξ t p)
        * familyXi (layerDomain side) (D.Q0 side) ξ t p)
      = (fun ξ t => derivWithin (fun z => sideA P side z (P.x0 t) t 0)
          (Icc P.stateLo P.stateHi) (outer φm φp side (P.x0 t) t
            + Q0cand P φm φp side ξ t p)
        * familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p) := by
    funext ξ t
    rw [hQ0 side]
  rw [hcoef, hcoefX, layerOp_q0_shape (J := layerDomain side) (p := p)
    (a := fun ξ t => sideA P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
      (P.x0 t) t 0)
    (ax := fun ξ t => derivWithin (fun z => sideA P side z (P.x0 t) t 0)
      (Icc P.stateLo P.stateHi) (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
      * familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p) side t ξ]
  have hzero : layerOp (layerDomain side)
      (fun ξ t => sideA P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
        (P.x0 t) t 0)
      (fun ξ t => derivWithin (fun z => sideA P side z (P.x0 t) t 0)
        (Icc P.stateLo P.stateHi) (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
        * familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p)
      (fun z s => familyP (Q0cand P φm φp side) z s p) ξ t = 0 := by
    cases side
    · simpa only [layerOp, xi2, xi2xi2, layerDomain, sideA, outer]
        using pDeriv_Q0_layerOp_minus i t hp hξ
    · simpa only [layerOp, xi2, xi2xi2, layerDomain, sideA, outer]
        using pDeriv_Q0_layerOp_plus i t hp hξ
  rw [hzero]
  ring
theorem familyP_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∀ ξ t p, familyP (Q0cand P φm φp side) ξ (t + P.T) p
      = familyP (Q0cand P φm φp side) ξ t p := by
  intro ξ t p
  have hfun : (fun q => Q0cand P φm φp side ξ (t + P.T) q)
      = fun q => Q0cand P φm φp side ξ t q := by
    funext q
    exact Q0cand_periodic i side ξ t q
  simp only [familyP, hfun]
theorem q0cand_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∀ ξ t p, q0cand P φm φp E side ξ (t + P.T) p = q0cand P φm φp E side ξ t p := by
  intro ξ t p
  have hx : P.x0 (t + P.T) = P.x0 t := i.toInputs.h.geometry.interface_periodic t
  have hmem : (P.x0 t, t) ∈ sideDomain P side := by
    cases side
    · exact ⟨(i.toInputs.h.geometry.interface_inside t).1.le, le_rfl⟩
    · exact ⟨le_rfl, (i.toInputs.h.geometry.interface_inside t).2.le⟩
  have hmu := mu_periodic i side (P.x0 t) t hmem
  show - muSide P φm φp E side (P.x0 (t + P.T)) (t + P.T) * familyP (Q0cand P φm φp side) ξ (t + P.T) p
    = - muSide P φm φp E side (P.x0 t) t * familyP (Q0cand P φm φp side) ξ t p
  rw [hx, hmu, familyP_periodic i side ξ t p]
theorem q0cand_decay {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {M C κ : ℝ}
    (hM : ∀ side t, |muSide P φm φp E side (P.x0 t) t| ≤ M)
    (hb₁ : ∀ t z, z ≤ 0 →
      |familyP (Q0cand P φm φp .minus) z t (p₀ t)| ≤ C * Real.exp (-κ * |z|))
    (hb₂ : ∀ t z, 0 ≤ z →
      |familyP (Q0cand P φm φp .plus) z t (p₀ t)| ≤ C * Real.exp (-κ * |z|)) :
    ∀ side ξ t, ξ ∈ layerDomain side →
      |q0cand P φm φp E side ξ t (p₀ t)| ≤ M * C * Real.exp (-κ * |ξ|) := by
  intro side ξ t hξ
  have habs : |q0cand P φm φp E side ξ t (p₀ t)|
      = |muSide P φm φp E side (P.x0 t) t| * |familyP (Q0cand P φm φp side) ξ t (p₀ t)| := by
    show |- muSide P φm φp E side (P.x0 t) t * familyP (Q0cand P φm φp side) ξ t (p₀ t)|
      = |muSide P φm φp E side (P.x0 t) t| * |familyP (Q0cand P φm φp side) ξ t (p₀ t)|
    rw [abs_mul, abs_neg]
  rw [habs]
  have hdec : |familyP (Q0cand P φm φp side) ξ t (p₀ t)| ≤ C * Real.exp (-κ * |ξ|) := by
    cases side
    · exact hb₁ t ξ hξ
    · exact hb₂ t ξ hξ
  calc |muSide P φm φp E side (P.x0 t) t| * |familyP (Q0cand P φm φp side) ξ t (p₀ t)|
      ≤ M * (C * Real.exp (-κ * |ξ|)) :=
        mul_le_mul (hM side t) hdec (abs_nonneg _) (le_trans (abs_nonneg _) (hM side t))
    _ = M * C * Real.exp (-κ * |ξ|) := by ring
end Rev128SecondOrderBarrier
