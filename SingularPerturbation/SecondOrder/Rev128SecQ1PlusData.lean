import SingularPerturbation.SecondOrder.Rev128SecQ1Right

set_option autoImplicit false
open Set Filter
open MeasureTheory
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical
open DiplomPhysical.Pullback.RegularData
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {Qm Qp : Field} {q q' : ℝ}
theorem pDeriv_famQ0_jet {A : ℝ → ℝ} {φ pm : ℝ} (h : FamCore A φ pm) {p : ℝ}
    (hp : p ∈ Ioo φ pm) {ξ : ℝ} (hξ : ξ ≤ 0) :
    HasDerivWithinAt (fun z => deriv (fun q => famQ0 A φ pm z q) p)
      (A (φ + famQ0 A φ pm ξ p) * deriv (fun q => famQ0 A φ pm ξ q) p) (Iic 0) ξ := by
  set Φ : ℝ → ℝ := fun u => Diplom.FF A φ u with hΦdef
  have hΦpos : 0 < Φ p := h.phi_pos ⟨hp.1, hp.2.le⟩
  have hquot : ∀ z ≤ 0, deriv (fun q => famQ0 A φ pm z q) p = Φ (φ + famQ0 A φ pm z p) / Φ p := by
    intro z hz
    rw [h.famQ0_parameter_bridge (p := p) hp hz]
    have hxi : deriv (fun y => famQ0 A φ pm y p) z = Φ (φ + famQ0 A φ pm z p) :=
      (h.famQ0_hasDerivAt (p := p) hp hz).deriv
    have hzero : deriv (fun y => famQ0 A φ pm y p) 0 = Φ p := h.famQ0_deriv_zero hp
    simp only [hΦdef] at hxi hzero ⊢
    rw [hxi, hzero]
  have hnum : HasDerivWithinAt (fun z => Φ (φ + famQ0 A φ pm z p))
      (A (φ + famQ0 A φ pm ξ p) * Φ (φ + famQ0 A φ pm ξ p)) (Iic 0) ξ := by
    have hinner : HasDerivWithinAt (fun z => φ + famQ0 A φ pm z p)
        (Φ (φ + famQ0 A φ pm ξ p)) (Iic 0) ξ := by
      have h0 := (h.famQ0_hasDerivAt (p := p) hp hξ).const_add φ
      have hval : Diplom.FF A φ (φ + famQ0 A φ pm ξ p) = Φ (φ + famQ0 A φ pm ξ p) := rfl
      rw [hval] at h0
      exact h0.hasDerivWithinAt
    exact (Diplom.FF_hasDerivAt A φ _ (h.cont)).comp_hasDerivWithinAt ξ hinner
  have hdiv := hnum.div_const (Φ p)
  have hmain : HasDerivWithinAt (fun z => deriv (fun q => famQ0 A φ pm z q) p)
      (A (φ + famQ0 A φ pm ξ p) * Φ (φ + famQ0 A φ pm ξ p) / Φ p) (Iic 0) ξ :=
    hdiv.congr (fun z hz => hquot z hz) (hquot ξ hξ)
  have hval : A (φ + famQ0 A φ pm ξ p) * Φ (φ + famQ0 A φ pm ξ p) / Φ p
      = A (φ + famQ0 A φ pm ξ p) * deriv (fun q => famQ0 A φ pm ξ q) p := by
    rw [hquot ξ hξ, mul_div_assoc]
  rwa [hval] at hmain
theorem familyP_plus_local (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ) {p : ℝ}
    (hp : p ∈ Ioo (φm (P.x0 t) t) (φp (P.x0 t) t)) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    familyP (Q0cand P φm φp .plus) ξ t p
      = deriv (fun w => famQ0 (famCoeff P .plus t) (phiTrace P φm φp .plus t)
          (pmTrace P φm φp .plus t) (-ξ) w) (-p) := by
  have hc := famCoreP i t
  have hp' : (-p) ∈ Ioo (phiTrace P φm φp .plus t) (pmTrace P φm φp .plus t) := by
    simp only [phiTrace, pmTrace, traceP, traceM]
    exact ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have hf : HasDerivAt (fun w => famQ0 (famCoeff P .plus t) (phiTrace P φm φp .plus t)
      (pmTrace P φm φp .plus t) (-ξ) w)
      (deriv (fun w => famQ0 (famCoeff P .plus t) (phiTrace P φm φp .plus t)
        (pmTrace P φm φp .plus t) (-ξ) w) (-p)) (-p) :=
    ((hc.famQ0_parameter_hasDerivAt (p := -p) hp' (ξ := -ξ) (by linarith)).differentiableAt).hasDerivAt
  have h2 := hasDerivAt_neg_comp_neg hf
  simp only [familyP, Q0cand]
  exact h2.deriv
theorem pDeriv_Q0_hasDerivWithin_plus (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ)
    {p : ℝ} (hp : p ∈ Ioo (φm (P.x0 t) t) (φp (P.x0 t) t)) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    HasDerivWithinAt (fun z => familyP (Q0cand P φm φp .plus) z t p)
      (P.Ap (φp (P.x0 t) t + Q0cand P φm φp .plus ξ t p) (P.x0 t) t 0
        * familyP (Q0cand P φm φp .plus) ξ t p) (Ici 0) ξ := by
  have hc := famCoreP i t
  have hp' : (-p) ∈ Ioo (phiTrace P φm φp .plus t) (pmTrace P φm φp .plus t) := by
    simp only [phiTrace, pmTrace, traceP, traceM]
    exact ⟨by linarith [hp.2], by linarith [hp.1]⟩

  have hjet := pDeriv_famQ0_jet hc (p := -p) hp' (ξ := -ξ) (by linarith)

  have hmaps : MapsTo (fun z : ℝ => -z) (Ici 0) (Iic 0) := fun z hz => by
    simp only [mem_Iic]
    have h := hz
    simp only [mem_Ici] at h
    linarith
  have hcomp := hjet.comp ξ (hasDerivAt_id ξ).neg.hasDerivWithinAt hmaps

  have hval : (reflCoeff (sideCoeff P .plus t)
        (-φp (P.x0 t) t + famQ0 (reflCoeff (sideCoeff P .plus t)) (-φp (P.x0 t) t)
          (-φm (P.x0 t) t) (-ξ) (-p))
      * deriv (fun q => famQ0 (reflCoeff (sideCoeff P .plus t)) (-φp (P.x0 t) t)
          (-φm (P.x0 t) t) (-ξ) q) (-p)) * (-1)
      = P.Ap (φp (P.x0 t) t + Q0cand P φm φp .plus ξ t p) (P.x0 t) t 0
        * deriv (fun q => famQ0 (reflCoeff (sideCoeff P .plus t)) (-φp (P.x0 t) t)
            (-φm (P.x0 t) t) (-ξ) q) (-p) := by
    have hqmem : famQ0 (famCoeff P .plus t) (phiTrace P φm φp .plus t) (pmTrace P φm φp .plus t)
        (-ξ) (-p) ∈ Ioc 0 (pmTrace P φm φp .plus t - phiTrace P φm φp .plus t) :=
      hc.famQ0_mem (p := -p) hp' (ξ := -ξ) (by linarith)
    have hamp' : phiTrace P φm φp .plus t + famQ0 (famCoeff P .plus t) (phiTrace P φm φp .plus t)
          (pmTrace P φm φp .plus t) (-ξ) (-p)
        ∈ Icc (phiTrace P φm φp .plus t) (pmTrace P φm φp .plus t) :=
      ⟨by linarith [hqmem.1], by linarith [hqmem.2]⟩
    have huI : (-(φp (P.x0 t) t + Q0cand P φm φp .plus ξ t p)) ∈ sideIv P .plus := by
      have h2 : phiTrace P φm φp .plus t + famQ0 (famCoeff P .plus t) (phiTrace P φm φp .plus t)
          (pmTrace P φm φp .plus t) (-ξ) (-p)
          = -(φp (P.x0 t) t + Q0cand P φm φp .plus ξ t p) := by
        simp only [Q0cand, famCoeff, phiTrace, pmTrace, traceP, traceM]
        ring_nf
      rw [← h2]
      exact sideIv_convex P .plus (sliceA_mem i t .plus) (pmTrace_mem i .plus t)
        (mem_uIcc.mpr (Or.inl hamp'))
    have hclamp : reflCoeff (sideCoeff P .plus t) (-(φp (P.x0 t) t + Q0cand P φm φp .plus ξ t p))
        = -P.Ap (φp (P.x0 t) t + Q0cand P φm φp .plus ξ t p) (P.x0 t) t 0 := by
      have h1 : reflCoeff (sideCoeff P .plus t) (-(φp (P.x0 t) t + Q0cand P φm φp .plus ξ t p))
          = famCoeff P .plus t (-(φp (P.x0 t) t + Q0cand P φm φp .plus ξ t p)) := rfl
      rw [h1, famCoeff_eq_sliceA i .plus t huI]
      simp only [sliceA, neg_neg]
    have hamp'eq : (-φp (P.x0 t) t + famQ0 (reflCoeff (sideCoeff P .plus t)) (-φp (P.x0 t) t)
          (-φm (P.x0 t) t) (-ξ) (-p))
        = -(φp (P.x0 t) t + Q0cand P φm φp .plus ξ t p) := by
      simp only [Q0cand]
      ring
    rw [hamp'eq, hclamp]
    ring
  rw [hval] at hcomp
  simp only [Function.comp_def] at hcomp
  have hEq : ∀ z ∈ Ici (0:ℝ), familyP (Q0cand P φm φp .plus) z t p
      = deriv (fun q => famQ0 (reflCoeff (sideCoeff P .plus t)) (-φp (P.x0 t) t)
          (-φm (P.x0 t) t) (-z) q) (-p) := by
    intro z hz
    have h := familyP_plus_local i t hp hz
    simpa only [famCoeff, phiTrace, pmTrace, traceM, traceP] using h
  have hmain := hcomp.congr (fun z hz => hEq z hz) (hEq ξ hξ)
  rw [← hEq ξ hξ] at hmain
  exact hmain
end Rev128SecondOrderBarrier
