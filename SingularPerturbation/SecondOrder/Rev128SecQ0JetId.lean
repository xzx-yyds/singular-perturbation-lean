import SingularPerturbation.SecondOrder.Rev128SecQ0Barrier
import SingularPerturbation.SecondOrder.Rev128SecQ0TailCore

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
theorem famQ0_pDeriv_eq {A : ℝ → ℝ} {φ pm : ℝ} (h : FamCore A φ pm) {p : ℝ}
    (hp : p ∈ Ioo φ pm) :
    ∀ ξ ≤ (0 : ℝ), deriv (fun q => famQ0 A φ pm ξ q) p
      = Diplom.FF A φ (φ + famQ0 A φ pm ξ p) / Diplom.FF A φ p := by
  intro ξ hξ
  have hb := h.famQ0_parameter_bridge (p := p) hp hξ
  have hxi := (h.famQ0_hasDerivAt (p := p) hp hξ).deriv
  have hzero : deriv (fun y => famQ0 A φ pm y p) 0 = Diplom.FF A φ p :=
    h.famQ0_deriv_zero hp
  rw [hb, hxi, hzero]
theorem familyP_Q0cand_eq_minus (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ) {p : ℝ}
    (hp : p ∈ Ioo (φm (P.x0 t) t) (φp (P.x0 t) t)) :
    ∀ ξ ≤ (0 : ℝ), familyP (Q0cand P φm φp .minus) ξ t p
      = Diplom.FF (sideCoeff P .minus t) (φm (P.x0 t) t)
          (φm (P.x0 t) t + Q0cand P φm φp .minus ξ t p)
        / Diplom.FF (sideCoeff P .minus t) (φm (P.x0 t) t) p := by
  intro ξ hξ
  have h := famQ0_pDeriv_eq (famCoreM i t) (p := p) hp ξ hξ
  simpa only [familyP, Q0cand] using h
theorem familyP_Q0cand_eq_plus (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ) {p : ℝ}
    (hp : p ∈ Ioo (φm (P.x0 t) t) (φp (P.x0 t) t)) :
    ∀ ξ, 0 ≤ ξ → familyP (Q0cand P φm φp .plus) ξ t p
      = Diplom.FF (sideCoeff P .plus t) (φp (P.x0 t) t)
          (φp (P.x0 t) t + Q0cand P φm φp .plus ξ t p)
        / Diplom.FF (sideCoeff P .plus t) (φp (P.x0 t) t) p := by
  intro ξ hξ
  have hc := famCoreP i t
  have hφ'e : phiTrace P φm φp .plus t = (-(φp (P.x0 t) t)) := rfl
  have hpme : pmTrace P φm φp .plus t = (-(φm (P.x0 t) t)) := rfl
  have hp' : (-p) ∈ Ioo (phiTrace P φm φp .plus t) (pmTrace P φm φp .plus t) := by
    rw [hφ'e, hpme, mem_Ioo]
    exact ⟨neg_lt_neg_iff.mpr hp.2, neg_lt_neg_iff.mpr hp.1⟩

  have h1 : deriv (fun q => famQ0 (reflCoeff (sideCoeff P .plus t)) (-(φp (P.x0 t) t))
      (-(φm (P.x0 t) t)) (-ξ) q) (-p)
      = Diplom.FF (reflCoeff (sideCoeff P .plus t)) (-(φp (P.x0 t) t))
          (-(φp (P.x0 t) t) + famQ0 (reflCoeff (sideCoeff P .plus t)) (-(φp (P.x0 t) t))
            (-(φm (P.x0 t) t)) (-ξ) (-p))
        / Diplom.FF (reflCoeff (sideCoeff P .plus t)) (-(φp (P.x0 t) t)) (-p) :=
    famQ0_pDeriv_eq hc (p := -p) hp' (-ξ) (by linarith)
  have hneg : familyP (Q0cand P φm φp .plus) ξ t p
      = deriv (fun q => famQ0 (reflCoeff (sideCoeff P .plus t)) (-(φp (P.x0 t) t))
          (-(φm (P.x0 t) t)) (-ξ) q) (-p) := by
    have hf : HasDerivAt (fun w => famQ0 (reflCoeff (sideCoeff P .plus t)) (-(φp (P.x0 t) t))
        (-(φm (P.x0 t) t)) (-ξ) w)
        (deriv (fun w => famQ0 (reflCoeff (sideCoeff P .plus t)) (-(φp (P.x0 t) t))
          (-(φm (P.x0 t) t)) (-ξ) w) (-p)) (-p) :=
      ((hc.famQ0_parameter_hasDerivAt (p := -p) hp' (ξ := -ξ) (by linarith)).differentiableAt).hasDerivAt
    simp only [familyP, Q0cand]
    exact (hasDerivAt_neg_comp_neg hf).deriv

  have key : ∀ u : ℝ, Diplom.FF (reflCoeff (sideCoeff P .plus t)) (-(φp (P.x0 t) t)) u
      = Diplom.FF (sideCoeff P .plus t) (φp (P.x0 t) t) (-u) := by
    intro u
    rw [show reflCoeff (sideCoeff P .plus t) = fun v => - sideCoeff P .plus t (-v) from rfl]
    exact DiplomEngine.FirstOrderGeneral.Phase.FF_reflect (sideCoeff P .plus t)
      (φp (P.x0 t) t) u
  have hnum : (-(φp (P.x0 t) t) + famQ0 (reflCoeff (sideCoeff P .plus t)) (-(φp (P.x0 t) t))
        (-(φm (P.x0 t) t)) (-ξ) (-p))
      = -(φp (P.x0 t) t + Q0cand P φm φp .plus ξ t p) := by
    simp only [Q0cand]
    ring
  rw [hneg, h1, hnum, key, key]
  simp only [neg_neg]
theorem familyXi_familyP_Q0cand_minus (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ)
    {p : ℝ} (hp : p ∈ Ioo (φm (P.x0 t) t) (φp (P.x0 t) t)) {ξ : ℝ} (hξ : ξ ≤ 0) :
    familyXi (Iic 0) (familyP (Q0cand P φm φp .minus)) ξ t p
      = P.Am (φm (P.x0 t) t + Q0cand P φm φp .minus ξ t p) (P.x0 t) t 0
        * familyP (Q0cand P φm φp .minus) ξ t p :=
  (pDeriv_Q0_hasDerivWithin_minus i t hp hξ).derivWithin (uniqueDiffWithinAt_Iic_zero hξ)
theorem familyXi_familyP_Q0cand_plus (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ)
    {p : ℝ} (hp : p ∈ Ioo (φm (P.x0 t) t) (φp (P.x0 t) t)) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    familyXi (Ici 0) (familyP (Q0cand P φm φp .plus)) ξ t p
      = P.Ap (φp (P.x0 t) t + Q0cand P φm φp .plus ξ t p) (P.x0 t) t 0
        * familyP (Q0cand P φm φp .plus) ξ t p :=
  (pDeriv_Q0_hasDerivWithin_plus i t hp hξ).derivWithin (uniqueDiffWithinAt_Ici_zero hξ)
theorem familyXi_familyP_Q0cand (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    (t : ℝ) {p : ℝ} (hp : p ∈ Ioo (φm (P.x0 t) t) (φp (P.x0 t) t)) {ξ : ℝ}
    (hξ : ξ ∈ layerDomain side) :
    familyXi (layerDomain side) (familyP (Q0cand P φm φp side)) ξ t p
      = sideA P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
          (P.x0 t) t 0 * familyP (Q0cand P φm φp side) ξ t p := by
  cases side
  · exact familyXi_familyP_Q0cand_minus i t hp hξ
  · exact familyXi_familyP_Q0cand_plus i t hp hξ
theorem familyXiXi_familyP_Q0cand_minus (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ)
    {p : ℝ} (hp : p ∈ Ioo (φm (P.x0 t) t) (φp (P.x0 t) t)) {ξ : ℝ} (hξ : ξ ≤ 0) :
    familyXiXi (Iic 0) (familyP (Q0cand P φm φp .minus)) ξ t p
      = (derivWithin (fun y => P.Am y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
            (φm (P.x0 t) t + Q0cand P φm φp .minus ξ t p)
          * familyXi (Iic 0) (Q0cand P φm φp .minus) ξ t p
        + P.Am (φm (P.x0 t) t + Q0cand P φm φp .minus ξ t p) (P.x0 t) t 0
          * P.Am (φm (P.x0 t) t + Q0cand P φm φp .minus ξ t p) (P.x0 t) t 0)
        * familyP (Q0cand P φm φp .minus) ξ t p := by
  have hy := pDeriv_Q0_hasDerivWithin_minus i t hp hξ
  have hEq : ∀ z ∈ Iic (0 : ℝ),
      derivWithin (fun w => familyP (Q0cand P φm φp .minus) w t p) (Iic 0) z
        = P.Am (φm (P.x0 t) t + Q0cand P φm φp .minus z t p) (P.x0 t) t 0
          * familyP (Q0cand P φm φp .minus) z t p := by
    intro z hz
    exact (pDeriv_Q0_hasDerivWithin_minus i t hp hz).derivWithin (uniqueDiffWithinAt_Iic_zero hz)
  have hAy := (layerCoef_hasDerivWithin_minus i t hp hξ).mul hy
  have h2 := hAy.congr hEq (hEq ξ hξ)
  have hxi' := h2.derivWithin (uniqueDiffWithinAt_Iic_zero hξ)
  simp only [familyXiXi, familyXi] at hxi' ⊢
  rw [hxi']
  ring
theorem familyXiXi_familyP_Q0cand_plus (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ)
    {p : ℝ} (hp : p ∈ Ioo (φm (P.x0 t) t) (φp (P.x0 t) t)) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    familyXiXi (Ici 0) (familyP (Q0cand P φm φp .plus)) ξ t p
      = (derivWithin (fun y => P.Ap y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
            (φp (P.x0 t) t + Q0cand P φm φp .plus ξ t p)
          * familyXi (Ici 0) (Q0cand P φm φp .plus) ξ t p
        + P.Ap (φp (P.x0 t) t + Q0cand P φm φp .plus ξ t p) (P.x0 t) t 0
          * P.Ap (φp (P.x0 t) t + Q0cand P φm φp .plus ξ t p) (P.x0 t) t 0)
        * familyP (Q0cand P φm φp .plus) ξ t p := by
  have hy := pDeriv_Q0_hasDerivWithin_plus i t hp hξ
  have hEq : ∀ z ∈ Ici (0 : ℝ),
      derivWithin (fun w => familyP (Q0cand P φm φp .plus) w t p) (Ici 0) z
        = P.Ap (φp (P.x0 t) t + Q0cand P φm φp .plus z t p) (P.x0 t) t 0
          * familyP (Q0cand P φm φp .plus) z t p := by
    intro z hz
    exact (pDeriv_Q0_hasDerivWithin_plus i t hp hz).derivWithin (uniqueDiffWithinAt_Ici_zero hz)
  have hAy := (layerCoef_hasDerivWithin_plus i t hp hξ).mul hy
  have h2 := hAy.congr hEq (hEq ξ hξ)
  have hxi' := h2.derivWithin (uniqueDiffWithinAt_Ici_zero hξ)
  simp only [familyXiXi, familyXi] at hxi' ⊢
  rw [hxi']
  ring
theorem familyXiXi_familyP_Q0cand (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    (t : ℝ) {p : ℝ} (hp : p ∈ Ioo (φm (P.x0 t) t) (φp (P.x0 t) t)) {ξ : ℝ}
    (hξ : ξ ∈ layerDomain side) :
    familyXiXi (layerDomain side) (familyP (Q0cand P φm φp side)) ξ t p
      = (derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
            (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
          * familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p
        + sideA P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
            (P.x0 t) t 0
          * sideA P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
            (P.x0 t) t 0)
        * familyP (Q0cand P φm φp side) ξ t p := by
  cases side
  · exact familyXiXi_familyP_Q0cand_minus i t hp hξ
  · exact familyXiXi_familyP_Q0cand_plus i t hp hξ
theorem familyJet_q0_zero_t (side : Side) (a c : ℕ) (ξ t p : ℝ) :
    familyJet (layerDomain side) (q0cand P φm φp E side) a 0 c ξ t p
      = -muSide P φm φp E side (P.x0 t) t
        * familyJet (layerDomain side) (familyP (Q0cand P φm φp side)) a 0 c ξ t p := by
  have hinner : ∀ q : ℝ,
      iteratedDerivWithin a (fun y => q0cand P φm φp E side y t q) (layerDomain side) ξ
        = -muSide P φm φp E side (P.x0 t) t
          * iteratedDerivWithin a (fun y => familyP (Q0cand P φm φp side) y t q)
              (layerDomain side) ξ := by
    intro q
    have hfun : (fun y => q0cand P φm φp E side y t q)
        = fun y => -muSide P φm φp E side (P.x0 t) t
            * familyP (Q0cand P φm φp side) y t q := by
      funext y
      rfl
    rw [hfun, iteratedDerivWithin_const_mul_field]
  simp only [familyJet, iteratedDeriv_zero]
  simp only [hinner]
  rw [iteratedDeriv_const_mul_field]
theorem familyJet_q0_zero_t_abs_le {C κ M : ℝ} (hM : 0 ≤ M) (a c : ℕ)
    (hjet : ∀ (side : Side) (ξ t p : ℝ), ξ ∈ layerDomain side →
      |familyJet (layerDomain side) (familyP (Q0cand P φm φp side)) a 0 c ξ t p|
        ≤ C * Real.exp (-κ * |ξ|))
    (hmu : ∀ (side : Side) (t : ℝ), |muSide P φm φp E side (P.x0 t) t| ≤ M) :
    ∀ (side : Side) (ξ t p : ℝ), ξ ∈ layerDomain side →
      |familyJet (layerDomain side) (q0cand P φm φp E side) a 0 c ξ t p|
        ≤ M * C * Real.exp (-κ * |ξ|) := by
  intro side ξ t p hξ
  rw [familyJet_q0_zero_t, abs_mul, abs_neg]
  have h1 : |muSide P φm φp E side (P.x0 t) t| ≤ M := hmu side t
  have h2 := hjet side ξ t p hξ
  have h0 : (0 : ℝ) ≤ Real.exp (-κ * |ξ|) := (Real.exp_pos _).le
  calc |muSide P φm φp E side (P.x0 t) t|
        * |familyJet (layerDomain side) (familyP (Q0cand P φm φp side)) a 0 c ξ t p|
      ≤ M * (C * Real.exp (-κ * |ξ|)) :=
        mul_le_mul h1 h2 (abs_nonneg _) hM
    _ = M * C * Real.exp (-κ * |ξ|) := by ring
end Rev128SecondOrderBarrier
