import SingularPerturbation.SecondOrder.Rev128SecQ0TailB1U

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {Qm Qp : Field}
theorem tube_eventually (i : SecondBarrierInputsSimple P φm φp p₀ E) {t p : ℝ}
    (hlo : φm (P.x0 t) t < p) (hhi : p < φp (P.x0 t) t) :
    ∀ᶠ s in 𝓝 t, traceM P φm s < p ∧ p < traceP P φp s := by
  have hcm : Continuous (fun s => φm (P.x0 s) s) := (outer_trace_contDiff i .minus).continuous
  have hcp : Continuous (fun s => φp (P.x0 s) s) := (outer_trace_contDiff i .plus).continuous
  exact (hcm.continuousAt.eventually (Iio_mem_nhds hlo)).and
    (hcp.continuousAt.eventually (Ioi_mem_nhds hhi))
theorem familyP_Q0cand_eq_div (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {t p ξ : ℝ} (hlo : φm (P.x0 t) t < p) (hhi : p < φp (P.x0 t) t)
    (hξ : ξ ∈ layerDomain side) :
    familyP (Q0cand P φm φp side) ξ t p
      = familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p
        / familyXi (layerDomain side) (Q0cand P φm φp side) 0 t p := by
  have h0 : outer φm φp side (P.x0 t) t + Q0cand P φm φp side 0 t p = p := by
    rw [Q0cand_boundary i side t p hlo hhi]; ring
  rw [familyP_Q0cand_eq_all i hlo hhi hξ, familyXi_Q0cand_eq_all i hlo hhi hξ,
    familyXi_Q0cand_eq_all i hlo hhi (layerDomain_zero side), h0]
theorem familyXi_zero_Q0cand_pos (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {t p : ℝ} (hlo : φm (P.x0 t) t < p) (hhi : p < φp (P.x0 t) t) :
    0 < familyXi (layerDomain side) (Q0cand P φm φp side) 0 t p := by
  have h0 : outer φm φp side (P.x0 t) t + Q0cand P φm φp side 0 t p = p := by
    rw [Q0cand_boundary i side t p hlo hhi]; ring
  rw [familyXi_Q0cand_eq_all i hlo hhi (layerDomain_zero side), h0]
  exact phiS_pos i side t hlo hhi
theorem familyJet_b1_zero_eq_deriv {J : Set ℝ} {Q : Family} {ξ t p : ℝ} :
    familyJet J Q 0 1 0 ξ t p = deriv (fun s => Q ξ s p) t := by
  simp [familyJet]
theorem familyJet_b1_one_eq_deriv {J : Set ℝ} {Q : Family} {ξ t p : ℝ} :
    familyJet J Q 1 1 0 ξ t p
      = deriv (fun s => familyXi J Q ξ s p) t := by
  have hfun : (fun s => iteratedDerivWithin 1 (fun y => Q y s p) J ξ)
      = fun s => familyXi J Q ξ s p := by
    funext s
    simp only [familyXi, iteratedDerivWithin_one]
  simp only [familyJet, iteratedDeriv_zero, hfun]
  simp
theorem familyJet_b1_two_eq_deriv {J : Set ℝ} {Q : Family} {ξ t p : ℝ} :
    familyJet J Q 2 1 0 ξ t p
      = deriv (fun s => familyXiXi J Q ξ s p) t := by
  have hfun : (fun s => iteratedDerivWithin 2 (fun y => Q y s p) J ξ)
      = fun s => familyXiXi J Q ξ s p := by
    funext s
    simp only [familyXiXi, familyXi, iteratedDerivWithin_succ, iteratedDerivWithin_zero]
  simp only [familyJet, iteratedDeriv_zero, hfun]
  simp
theorem familyP_Q0cand_hasDerivAt_t (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {t p ξ : ℝ} (hlo : φm (P.x0 t) t < p) (hhi : p < φp (P.x0 t) t)
    (hξ : ξ ∈ layerDomain side) :
    HasDerivAt (fun s => familyP (Q0cand P φm φp side) ξ s p)
      (((q0T P φm φp side p ξ t
            * coefPair P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p, t)
            + q0R P φm φp side p ξ t)
          * familyXi (layerDomain side) (Q0cand P φm φp side) 0 t p
        - familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p
          * (q0T P φm φp side p 0 t
              * coefPair P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side 0 t p, t)
              + q0R P φm φp side p 0 t))
        / (familyXi (layerDomain side) (Q0cand P φm φp side) 0 t p) ^ 2) t := by
  have htube : traceM P φm t < p ∧ p < traceP P φp t := ⟨hlo, hhi⟩
  have h1 : HasDerivAt (fun s => familyXi (layerDomain side) (Q0cand P φm φp side) ξ s p)
      (q0T P φm φp side p ξ t
        * coefPair P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p, t)
        + q0R P φm φp side p ξ t) t := by
    have h := Q0xi_t_hasDerivAt i side hξ htube
    simpa only [q0R] using h
  have h2 : HasDerivAt (fun s => familyXi (layerDomain side) (Q0cand P φm φp side) 0 s p)
      (q0T P φm φp side p 0 t
        * coefPair P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side 0 t p, t)
        + q0R P φm φp side p 0 t) t := by
    have h := Q0xi_t_hasDerivAt i side (layerDomain_zero side) htube
    simpa only [q0R] using h
  have hne : familyXi (layerDomain side) (Q0cand P φm φp side) 0 t p ≠ 0 :=
    ne_of_gt (familyXi_zero_Q0cand_pos i side hlo hhi)
  have hdiv := h1.div h2 hne
  refine hdiv.congr_of_eventuallyEq ?_
  filter_upwards [tube_eventually i hlo hhi] with s hs
  exact familyP_Q0cand_eq_div i side hs.1 hs.2 hξ
end Rev128SecondOrderBarrier
