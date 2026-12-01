import SingularPerturbation.SecondOrder.Rev128SecHalfLineParamC2
import SingularPerturbation.SecondOrder.Rev128SecQ2PiecesInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.SideJets
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def q2Phi (side : Side) (p : ℝ) : ℝ → ℝ → ℝ :=
  fun ξ t => familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p
noncomputable def q2Coef (side : Side) (p : ℝ) : ℝ → ℝ → ℝ :=
  fun ξ t => sideA P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p) (P.x0 t) t 0
noncomputable def q2Src (D : Pieces) (side : Side) (p : ℝ) : ℝ → ℝ → ℝ :=
  fun ξ t => q2Source P φm φp p₀ E D side ξ t p
noncomputable def q2Bnd (side : Side) : ℝ → ℝ :=
  fun t => -outer2Frozen P φm φp E side (P.x0 t) t
noncomputable def q2Mass (D : Pieces) (side : Side) (t p : ℝ) : ℝ :=
  match side with
  | .minus => ∫ x in Iic 0, q2Src (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D .minus p x t
  | .plus => -∫ x in Ioi 0, q2Src (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D .plus p x t
noncomputable def q2Acc (D : Pieces) (side : Side) (t p : ℝ) : ℝ → ℝ :=
  fun z => (∫ x in (0 : ℝ)..z, q2Src (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      D side p x t) + q2Mass (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side t p
noncomputable def q2U (D : Pieces) (side : Side) (t p : ℝ) : ℝ → ℝ :=
  fun z => q2Acc (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side t p z
    / q2Phi (P := P) (φm := φm) (φp := φp) side p z t
noncomputable def q2cand (D : Pieces) (side : Side) : Family :=
  fun ξ t p => q2Phi (P := P) (φm := φm) (φp := φp) side p ξ t
    * (q2Bnd (P := P) (φm := φm) (φp := φp) (E := E) side t
        / q2Phi (P := P) (φm := φm) (φp := φp) side p 0 t
      + ∫ z in (0 : ℝ)..ξ, q2U (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side t p z)
theorem q2cand_boundary (D : Pieces) (side : Side) {t p : ℝ}
    (hΦ : q2Phi (P := P) (φm := φm) (φp := φp) side p 0 t ≠ 0) :
    q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side 0 t p
      = q2Bnd (P := P) (φm := φm) (φp := φp) (E := E) side t := by
  have h : q2Phi (P := P) (φm := φm) (φp := φp) side p 0 t
      * (q2Bnd (P := P) (φm := φm) (φp := φp) (E := E) side t
        / q2Phi (P := P) (φm := φm) (φp := φp) side p 0 t)
      = q2Bnd (P := P) (φm := φm) (φp := φp) (E := E) side t :=
    mul_div_cancel₀ _ hΦ
  simpa only [q2cand, intervalIntegral.integral_same, add_zero] using h
theorem uIcc_zero_subset (side : Side) {z : ℝ} (hz : z ∈ layerDomain side) :
    Set.uIcc (0 : ℝ) z ⊆ layerDomain side := by
  intro x hx
  cases side with
  | minus =>
    have hz' : z ≤ 0 := hz
    exact (Set.uIcc_of_ge hz' ▸ hx : x ∈ Set.Icc z 0).2
  | plus =>
    have hz' : 0 ≤ z := hz
    exact (Set.uIcc_of_le hz' ▸ hx : x ∈ Set.Icc 0 z).1
theorem q2Mass_periodic (D : Pieces) (side : Side) {t p : ℝ}
    (hH : ∀ z ∈ layerDomain side,
      q2Src (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side p z (t + P.T)
        = q2Src (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side p z t) :
    q2Mass (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side (t + P.T) p
      = q2Mass (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side t p := by
  cases side with
  | minus =>
    simp only [q2Mass]
    exact setIntegral_congr_fun measurableSet_Iic (fun z hz => hH z hz)
  | plus =>
    simp only [q2Mass]
    rw [setIntegral_congr_fun measurableSet_Ioi (fun z hz => hH z (le_of_lt hz))]
theorem q2cand_periodic (D : Pieces) (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {ξ t p : ℝ} (hξ : ξ ∈ layerDomain side)
    (hH : ∀ z ∈ layerDomain side,
      q2Src (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side p z (t + P.T)
        = q2Src (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side p z t)
    (hd : q2Bnd (P := P) (φm := φm) (φp := φp) (E := E) side (t + P.T)
      = q2Bnd (P := P) (φm := φm) (φp := φp) (E := E) side t) :
    q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side ξ (t + P.T) p
      = q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side ξ t p := by
  have hΦ : ∀ z, q2Phi (P := P) (φm := φm) (φp := φp) side p z (t + P.T)
      = q2Phi (P := P) (φm := φm) (φp := φp) side p z t := by
    intro z
    simp only [q2Phi, familyXi, Q0cand_periodic i]
  have hm : q2Mass (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side (t + P.T) p
      = q2Mass (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side t p :=
    q2Mass_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side hH
  have hU : ∀ z ∈ layerDomain side,
      q2U (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side (t + P.T) p z
        = q2U (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side t p z := by
    intro z hz
    have hi : (∫ x in (0 : ℝ)..z, q2Src (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
        D side p x (t + P.T))
        = ∫ x in (0 : ℝ)..z, q2Src (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
          D side p x t :=
      intervalIntegral.integral_congr (fun x hx => hH x (uIcc_zero_subset side hz hx))
    rw [q2U, q2U, q2Acc, q2Acc, hi, hm, hΦ]
  have hInt : (∫ z in (0 : ℝ)..ξ,
      q2U (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side (t + P.T) p z)
      = ∫ z in (0 : ℝ)..ξ,
        q2U (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D side t p z :=
    intervalIntegral.integral_congr (fun z hz => hU z (uIcc_zero_subset side hξ hz))
  simp only [q2cand]
  rw [hΦ, hd, hΦ, hInt]
end Rev128SecondOrderBarrier
