import SingularPerturbation.SecondOrder.Rev128SecQ0Tail20

open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstJet DiplomPhysical.Pullback.FirstMatch
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def Q1actual (P : EquationData) (φm φp : Field) (q q' E : ℝ) : Side → Family
  | .minus => fun ξ t p => Hfam (E := E) P φm φp q q' p ξ t
  | .plus => fun ξ t p => HfamP P φm φp q q' E p ξ t
theorem Q1_clamp_slice (i : SecondBarrierInputsSimple P φm φp p₀ E) {q q' r : ℝ} (hq : 0 < q) (hq' : 0 < q')
    (hg : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) (s : Side) {t p : ℝ}
    (hp : |p-p₀ t| < min r (min (q/2) (q'/2))) :
    (fun y => Qcl P φm φp q q' s y t p) = (fun y => Q0cand P φm φp s y t p) :=
  funext fun _ => Qcl_eq_Q0cand i hq hq' hg (min_le_right r _) s hp
theorem Q1cand_equation (i : SecondBarrierInputsSimple P φm φp p₀ E) {q q' r : ℝ} (hq : 0 < q) (hq' : 0 < q')
    (hg : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t)
    (ht : ∀ t p, |p-p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t)
    (D : Pieces) (hQ : ∀ s, D.Q0 s = Q0cand P φm φp s) :
    ∀ s ξ t p, ξ ∈ layerDomain s → |p-p₀ t| < min r (min (q/2) (q'/2)) →
      layerLinearOp P φm φp D s (Q1cand P φm φp q q' E s) ξ t p = Q1actual P φm φp q q' E s ξ t p := by
  intro s ξ t p hξ hp
  have he := Q1_clamp_slice i hq hq' hg s hp
  have hv := congrFun he ξ
  have hphase := ht t p (hp.trans_le (min_le_left _ _))
  have hd : deriv (fun y => Qcl P φm φp q q' s y t p) ξ = familyXi (layerDomain s) (Q0cand P φm φp s) ξ t p := by
    rw [he]; exact (derivWithin_eq_deriv_of_hasDerivAt (layerDomain_uniqueDiff s hξ) (Q0slice_xi_hasDerivAt i s hξ hphase)).symm
  rw [layerLinearOp_eq_layerOp,hQ]
  cases s with
  | minus =>
    obtain ⟨C,hC,k,hk,bd⟩ := Hfam_decay_minus i hq hq' hg
    have h := Q1L_equation i hq hq' hg p hC.le hk (fun t x hx => bd t p x hx) t ξ hξ
    change Qfam P φm φp q q' .minus p ξ t = _ at hv
    change deriv (fun y => Qfam P φm φp q q' .minus p y t) ξ = _ at hd
    simp only [layerOp,Q1coef,Q1coefX,FirstMatch.layerA,FirstMatch.layerAx,hv,hd] at h
    exact h
  | plus =>
    obtain ⟨C,hC,k,hk,bd⟩ := HfamP_decay i hq hq' hg
    have h := Q1R_equation i hq hq' hg p hC.le hk (fun t x hx => by simpa only [abs_of_nonneg hx] using bd t p x hx) t ξ hξ
    simp only [layerOp,Q1coefR,Q1coefXR,FirstMatch.layerA,FirstMatch.layerAx,hv,hd] at h
    exact h
end Rev128SecondOrderBarrier
