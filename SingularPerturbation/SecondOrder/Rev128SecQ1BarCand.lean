import SingularPerturbation.SecondOrder.Rev128SecQ1BarSourceTail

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
noncomputable def q1Src (D : Pieces) (side : Side) (σ p : ℝ) : ℝ → ℝ → ℝ :=
  fun ξ t => q1ExplicitSource (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
    (p₀ := p₀) (E := E) D side σ ξ t p
noncomputable def q1Mass (D : Pieces) (side : Side) (σ t p : ℝ) : ℝ :=
  match side with
  | .minus => ∫ x in Iic (0 : ℝ), q1Src (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) D .minus σ p x t
  | .plus => -∫ x in Ioi (0 : ℝ), q1Src (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) D .plus σ p x t
noncomputable def q1Acc (D : Pieces) (side : Side) (σ t p : ℝ) : ℝ → ℝ :=
  fun z => (∫ x in (0 : ℝ)..z, q1Src (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) D side σ p x t) +
    q1Mass (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E) D side σ t p
noncomputable def q1U (D : Pieces) (side : Side) (σ t p : ℝ) : ℝ → ℝ :=
  fun z => q1Acc (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
    D side σ t p z / q2Phi (P := P) (φm := φm) (φp := φp) side p z t
noncomputable def q1cand (D : Pieces) (side : Side) (σ : ℝ) : Family :=
  fun ξ t p => q2Phi (P := P) (φm := φm) (φp := φp) side p ξ t *
    ∫ z in (0 : ℝ)..ξ, q1U (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) D side σ t p z
theorem q1cand_boundary (D : Pieces) (side : Side) (σ t p : ℝ) :
    q1cand (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
      D side σ 0 t p = 0 := by
  simp only [q1cand, intervalIntegral.integral_same, mul_zero]
theorem q1Mass_periodic (D : Pieces) (side : Side) (σ : ℝ) {t p : ℝ}
    (hH : ∀ z ∈ layerDomain side,
      q1Src (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
        D side σ p z (t + P.T) =
      q1Src (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
        D side σ p z t) :
    q1Mass (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
        D side σ (t + P.T) p =
      q1Mass (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
        D side σ t p := by
  cases side with
  | minus =>
    simp only [q1Mass]
    exact setIntegral_congr_fun measurableSet_Iic (fun z hz => hH z hz)
  | plus =>
    simp only [q1Mass]
    rw [setIntegral_congr_fun measurableSet_Ioi (fun z hz => hH z (le_of_lt hz))]
theorem q1cand_periodic (D : Pieces) (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (side : Side) (σ : ℝ) {ξ t p : ℝ} (hξ : ξ ∈ layerDomain side)
    (hH : ∀ z ∈ layerDomain side,
      q1Src (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
        D side σ p z (t + P.T) =
      q1Src (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
        D side σ p z t) :
    q1cand (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
        D side σ ξ (t + P.T) p =
      q1cand (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
        D side σ ξ t p := by
  have hΦ : ∀ z, q2Phi (P := P) (φm := φm) (φp := φp) side p z (t + P.T) =
      q2Phi (P := P) (φm := φm) (φp := φp) side p z t := fun z => by
    simp only [q2Phi, familyXi, Q0cand_periodic i]
  have hm := q1Mass_periodic D side σ hH
  have hU : ∀ z ∈ layerDomain side,
      q1U (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
        D side σ (t + P.T) p z =
      q1U (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
        D side σ t p z := by
    intro z hz
    have hi : (∫ x in (0 : ℝ)..z, q1Src (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
        (p₀ := p₀) (E := E) D side σ p x (t + P.T)) =
        ∫ x in (0 : ℝ)..z, q1Src (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
        (p₀ := p₀) (E := E) D side σ p x t :=
      intervalIntegral.integral_congr (fun x hx => hH x (uIcc_zero_subset side hz hx))
    rw [q1U, q1U, q1Acc, q1Acc, hi, hm, hΦ]
  have hInt : (∫ z in (0 : ℝ)..ξ, q1U (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) D side σ (t + P.T) p z) =
      ∫ z in (0 : ℝ)..ξ, q1U (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) D side σ t p z :=
    intervalIntegral.integral_congr (fun z hz => hU z (uIcc_zero_subset side hξ hz))
  simp only [q1cand]
  rw [hΦ, hInt]
theorem c4StagePack_q1cand_periodic
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (σ : ℝ) {ξ t p : ℝ}
    (hξ : ξ ∈ layerDomain side) (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    q1cand (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
        (c4StagePiecesQ2P2 i4 fixed remaining) side σ ξ (t + P.T) p =
      q1cand (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
        (c4StagePiecesQ2P2 i4 fixed remaining) side σ ξ t p :=
  q1cand_periodic (c4StagePiecesQ2P2 i4 fixed remaining) i4.toSimple side σ hξ
    (fun z hz => c4StagePack_q1ExplicitSource_periodic i4 fixed remaining side σ hz hp)
theorem c4StagePack_q1Src_continuousOn
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (σ : ℝ) {t p : ℝ}
    (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    ContinuousOn (fun z => q1Src (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ p z t)
      (layerDomain side) :=
  slice_continuousOn_one (p₀ := p₀) (t := t) (p := p)
    (c4StagePack_q1ExplicitSource_contDiffOn_one i4 fixed remaining side σ) hp
theorem c4StagePack_q1Acc_deriv
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (σ : ℝ) {z t p : ℝ}
    (hz : z ∈ layerDomain side) (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    HasDerivWithinAt
      (fun y => q1Acc (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
        (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ t p y)
      (q1Src (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
        (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ p z t)
      (layerDomain side) z := by
  have h := (q2layerFTC side (c4StagePack_q1Src_continuousOn i4 fixed remaining side σ hp) hz).add_const
    (q1Mass (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
      (c4StagePiecesQ2P2 i4 fixed remaining) side σ t p)
  simpa only [q1Acc] using h
theorem c4StagePack_q1Acc_continuousOn
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (σ : ℝ) {t p : ℝ}
    (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    ContinuousOn (fun z => q1Acc (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ t p z)
      (layerDomain side) := by
  refine ((q2prim_continuousOn side
    (c4StagePack_q1Src_continuousOn i4 fixed remaining side σ hp)).add continuousOn_const).congr
    (fun z _ => rfl)
theorem c4StagePack_q1U_continuousOn
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (σ : ℝ) {t p : ℝ}
    (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    ContinuousOn (fun z => q1U (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ t p z)
      (layerDomain side) := by
  refine (c4StagePack_q1Acc_continuousOn i4 fixed remaining side σ hp).div
    (c4StagePack_q2Phi_continuousOn i4 fixed remaining side hp) ?_
  intro z hz
  exact (c4StagePack_q2Phi_pos i4 fixed remaining side hz hp).ne'
theorem c4StagePack_q1W_deriv
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (σ : ℝ) {z t p : ℝ}
    (hz : z ∈ layerDomain side) (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    HasDerivWithinAt
      (fun y => ∫ w in (0 : ℝ)..y, q1U (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
        (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ t p w)
      (q1U (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
        (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ t p z)
      (layerDomain side) z :=
  q2layerFTC side (c4StagePack_q1U_continuousOn i4 fixed remaining side σ hp) hz
theorem c4StagePack_q1PhiU
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (σ : ℝ) {t p z : ℝ}
    (hz : z ∈ layerDomain side) (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    q2Phi (P := P) (φm := φm) (φp := φp) side p z t *
        q1U (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
          (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ t p z =
      q1Acc (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
        (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ t p z :=
  mul_div_cancel₀ _ (c4StagePack_q2Phi_pos i4 fixed remaining side hz hp).ne'
theorem c4StagePack_q1cand_deriv_all
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (σ : ℝ) {t p : ℝ}
    (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    ∀ z ∈ layerDomain side,
      HasDerivWithinAt
        (fun w => q1cand (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
          (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ w t p)
        (q2Coef (P := P) (φm := φm) (φp := φp) side p z t *
            q1cand (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
              (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ z t p +
          q1Acc (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
            (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ t p z)
        (layerDomain side) z := fun ξ hξ =>
  q2green_deriv_guard (J := layerDomain side)
    (Φ := fun z => q2Phi (P := P) (φm := φm) (φp := φp) side p z t)
    (a := fun z => q2Coef (P := P) (φm := φm) (φp := φp) side p z t)
    (A := fun z => q1Acc (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ t p z)
    (U := fun z => q1U (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ t p z)
    (W := fun z => ∫ w in (0 : ℝ)..z, q1U (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ t p w)
    (Y := fun z => q1cand (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ z t p)
    (fun _ _ => rfl)
    (fun z hz => c4StagePack_q1PhiU i4 fixed remaining side σ hz hp)
    (fun z hz => c4StagePack_q2Phi_deriv i4 fixed remaining side hz hp)
    (fun z hz => c4StagePack_q1W_deriv i4 fixed remaining side σ hz hp) ξ hξ
theorem c4StagePack_q1cand_hasDerivWithinAt_xi
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (σ : ℝ) {ξ t p : ℝ}
    (hξ : ξ ∈ layerDomain side) (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    HasDerivWithinAt
      (fun z => q1cand (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
        (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ z t p)
      (q2Coef (P := P) (φm := φm) (φp := φp) side p ξ t *
          q1cand (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
            (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ ξ t p +
        q1Acc (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
          (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ t p ξ)
      (layerDomain side) ξ :=
  c4StagePack_q1cand_deriv_all i4 fixed remaining side σ hp ξ hξ
theorem c4StagePack_q1cand_hasDerivWithinAt_xixi
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (σ : ℝ) {ξ t p : ℝ}
    (hξ : ξ ∈ layerDomain side) (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    HasDerivWithinAt
      (fun z => derivWithin
        (fun w => q1cand (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
          (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ w t p)
        (layerDomain side) z)
      (derivWithin (fun u => sideA P side u (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
            (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p) *
          q2Phi (P := P) (φm := φm) (φp := φp) side p ξ t *
          q1cand (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
            (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ ξ t p +
        q2Coef (P := P) (φm := φm) (φp := φp) side p ξ t *
          (q2Coef (P := P) (φm := φm) (φp := φp) side p ξ t *
              q1cand (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
                (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ ξ t p +
            q1Acc (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
              (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ t p ξ) +
        q1Src (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
          (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ p ξ t)
      (layerDomain side) ξ :=
  q2Green_deriv_two (J := layerDomain side)
    (a := fun z => q2Coef (P := P) (φm := φm) (φp := φp) side p z t)
    (ax := fun z => derivWithin (fun u => sideA P side u (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
      (outer φm φp side (P.x0 t) t + Q0cand P φm φp side z t p) *
      q2Phi (P := P) (φm := φm) (φp := φp) side p z t)
    (A := fun z => q1Acc (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ t p z)
    (H := fun z => q1Src (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ p z t)
    (Y := fun z => q1cand (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ z t p)
    (layerDomain_uniqueDiffOn side)
    (c4StagePack_q1cand_deriv_all i4 fixed remaining side σ hp)
    (fun _ hz => c4StagePack_q2Coef_deriv i4 fixed remaining side hz hp)
    (fun _ hz => c4StagePack_q1Acc_deriv i4 fixed remaining side σ hz hp) ξ hξ
theorem c4StagePack_q1cand_equation_explicit
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (σ : ℝ) {ξ t p : ℝ}
    (hξ : ξ ∈ layerDomain side) (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    layerLinearOp P φm φp (c4StagePiecesQ2P2 i4 fixed remaining) side
        (q1cand (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
          (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ) ξ t p =
      q1ExplicitSource (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
        (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ ξ t p := by
  have hlay := q2green_layerOp_guard (J := layerDomain side)
    (a := fun z => q2Coef (P := P) (φm := φm) (φp := φp) side p z t)
    (ax := fun z => derivWithin (fun u => sideA P side u (P.x0 t) t 0)
      (Icc P.stateLo P.stateHi) (outer φm φp side (P.x0 t) t + Q0cand P φm φp side z t p) *
      q2Phi (P := P) (φm := φm) (φp := φp) side p z t)
    (A := fun z => q1Acc (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ t p z)
    (H := fun z => q1Src (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ p z t)
    (Y := fun z => q1cand (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ z t p)
    (layerDomain_uniqueDiffOn side)
    (c4StagePack_q1cand_deriv_all i4 fixed remaining side σ hp)
    (fun _ hz => c4StagePack_q2Coef_deriv i4 fixed remaining side hz hp)
    (fun _ hz => c4StagePack_q1Acc_deriv i4 fixed remaining side σ hz hp) hξ
  simpa only [layerLinearOp, q1Src, q2Coef, q2Phi, familyXi, familyXiXi, c4StagePiecesQ2P2,
    piecesWithQ2, instPieces, c4StagePieces, StageScales.install] using hlay
theorem c4StagePack_q1cand_equation
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (hm : DiplomPhysical.Pullback.Rev15.StrictSideMargin P φm φp)
    (side : Side) (σ : ℝ) {ξ t p : ℝ}
    (hξ : ξ ∈ layerDomain side) (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    layerLinearOp P φm φp (c4StagePiecesQ2P2 i4 fixed remaining) side
        (q1cand (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
          (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ) ξ t p =
      q1Source P φm φp Qm Qp p₀ E (c4StagePiecesQ2P2 i4 fixed remaining) side σ ξ t p :=
  (c4StagePack_q1cand_equation_explicit i4 fixed remaining side σ hξ hp).trans
    (c4StagePack_q1Source_eq_explicit i4 fixed remaining hm side σ hξ hp).symm
end Rev128SecondOrderBarrier
