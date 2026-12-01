import SingularPerturbation.SecondOrder.Rev128SecQ2EqInst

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
variable {J : Set ℝ} {Φ a A U W Y : ℝ → ℝ}
theorem q2green_deriv_guard
    (hY : ∀ z ∈ J, Y z = Φ z * W z)
    (hΦU : ∀ z ∈ J, Φ z * U z = A z)
    (hP : ∀ z ∈ J, HasDerivWithinAt Φ (a z * Φ z) J z)
    (hW : ∀ z ∈ J, HasDerivWithinAt W (U z) J z) :
    ∀ ξ ∈ J, HasDerivWithinAt Y (a ξ * Y ξ + A ξ) J ξ := by
  intro ξ hξ
  have h := (hP ξ hξ).mul (hW ξ hξ)
  have hval : a ξ * Φ ξ * W ξ + Φ ξ * U ξ = a ξ * Y ξ + A ξ := by
    rw [hY ξ hξ, hΦU ξ hξ]; ring
  have h2 : HasDerivWithinAt (fun z => Φ z * W z) (a ξ * Y ξ + A ξ) J ξ := by
    rw [← hval]; exact h
  exact h2.congr hY (hY ξ hξ)
def q2proj (side : Side) (x : ℝ) : ℝ := match side with
  | .minus => min x 0
  | .plus => max x 0
theorem q2proj_mem (side : Side) (s : ℝ) : q2proj side s ∈ layerDomain side := by
  cases side <;> simp only [q2proj, layerDomain, mem_Iic, mem_Ici] <;>
    first
      | exact min_le_right _ _
      | exact le_max_right _ _
theorem q2proj_id (side : Side) {s : ℝ} (hs : s ∈ layerDomain side) : q2proj side s = s := by
  cases side with
  | minus => exact min_eq_left hs
  | plus => exact max_eq_left hs
theorem q2prim_continuousOn {f : ℝ → ℝ} (side : Side) (h : ContinuousOn f (layerDomain side)) :
    ContinuousOn (fun z => ∫ y in (0 : ℝ)..z, f y) (layerDomain side) := by
  have hH : Continuous (fun s => f (q2proj side s)) :=
    h.comp_continuous (by cases side <;> unfold q2proj <;> fun_prop) (q2proj_mem side)
  have hprim : Continuous (fun z => ∫ y in (0 : ℝ)..z, f (q2proj side y)) :=
    intervalIntegral.continuous_primitive (fun a b => hH.intervalIntegrable a b) 0
  refine hprim.continuousOn.congr ?_
  intro z hz
  exact intervalIntegral.integral_congr
    (fun s hs => by rw [q2proj_id side (layerPath_sub side hz hs)])
theorem q2layerFTC {f : ℝ → ℝ} (side : Side) (h : ContinuousOn f (layerDomain side)) {x : ℝ}
    (hx : x ∈ layerDomain side) :
    HasDerivWithinAt (fun z => ∫ y in (0 : ℝ)..z, f y) (f x) (layerDomain side) x := by
  have hH : Continuous (fun s => f (q2proj side s)) :=
    h.comp_continuous (by cases side <;> unfold q2proj <;> fun_prop) (q2proj_mem side)
  have d := intervalIntegral.integral_hasDerivAt_right (a := (0 : ℝ)) (b := x)
    (hH.intervalIntegrable 0 x) hH.stronglyMeasurable.stronglyMeasurableAtFilter hH.continuousAt
  rw [q2proj_id side hx] at d
  refine d.hasDerivWithinAt.congr ?_ ?_
  · intro z hz
    exact intervalIntegral.integral_congr
      (fun s hs => by rw [q2proj_id side (layerPath_sub side hz hs)])
  · exact intervalIntegral.integral_congr
      (fun s hs => by rw [q2proj_id side (layerPath_sub side hx hs)])
theorem layerDomain_uniqueDiffOn (side : Side) : UniqueDiffOn ℝ (layerDomain side) := by
  cases side with
  | minus => exact uniqueDiffOn_Iic (0 : ℝ)
  | plus => exact uniqueDiffOn_Ici (0 : ℝ)
theorem slice_continuousOn_one {J : Set ℝ} {r : ℝ} {f : ℝ × (ℝ × ℝ) → ℝ} {t p : ℝ}
    (hf : ContDiffOn ℝ 1 f (J ×ˢ parameterDomain p₀ r)) (hp : |p - p₀ t| < r) :
    ContinuousOn (fun z => f (z, (t, p))) J :=
  hf.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun z hz => ⟨hz, hp⟩)
theorem c4StagePack_q2Phi_pos
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {z t p : ℝ}
    (hz : z ∈ layerDomain side) (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    0 < q2Phi (P := P) (φm := φm) (φp := φp) side p z t := by
  have i := SecondBarrierInputsC4.toSimple i4
  have htube := (instLaws i4 fixed remaining).tube_inside
  have hle : min (c4StagePack i4 fixed).r_com
      (min ((c4StagePack i4 fixed).q / 2) ((c4StagePack i4 fixed).q' / 2))
      = (c4StagePack i4 fixed).r_com :=
    min_eq_left (c4StagePack i4 fixed).radius_le
  exact familyXi_Q0cand_pos i (c4StagePack i4 fixed).pos.1 (c4StagePack i4 fixed).pos.2.1
    (c4StagePack i4 fixed).gap htube (by rw [hle]; exact hp) side hz
theorem c4StagePack_q2Phi_continuousOn
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {t p : ℝ}
    (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    ContinuousOn (fun z => q2Phi (P := P) (φm := φm) (φp := φp) side p z t)
      (layerDomain side) := by
  have i := SecondBarrierInputsC4.toSimple i4
  have hc := (Q0cand_familyClass i (instLaws i4 fixed remaining).tube_inside side).xi_c1
  exact slice_continuousOn_one (p₀ := p₀) (t := t) (p := p) hc hp
theorem c4StagePack_q2Phi_deriv
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {z t p : ℝ}
    (hz : z ∈ layerDomain side) (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    HasDerivWithinAt (fun y => q2Phi (P := P) (φm := φm) (φp := φp) side p y t)
      (q2Coef (P := P) (φm := φm) (φp := φp) side p z t
        * q2Phi (P := P) (φm := φm) (φp := φp) side p z t) (layerDomain side) z := by
  have i := SecondBarrierInputsC4.toSimple i4
  have htube := (instLaws i4 fixed remaining).tube_inside
  have hphase := htube t p hp
  have h := (Q0cand_familyClass i htube side).has_xixi z t p hz hp
  rw [Q0cand_ode i side z t p hz hphase.1 hphase.2] at h
  simpa only [q2Phi, q2Coef] using h
theorem c4StagePack_q2Src_continuousOn
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {t p : ℝ}
    (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    ContinuousOn (fun z => q2Src (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      (instPieces i4 fixed remaining) side p z t) (layerDomain side) :=
  slice_continuousOn_one (p₀ := p₀) (t := t) (p := p)
    (c4StagePack_q2Source_contDiffOn_one (i4 := i4) (fixed := fixed) (remaining := remaining)
      side) hp
theorem c4StagePack_q2Acc_deriv
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {z t p : ℝ}
    (hz : z ∈ layerDomain side) (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    HasDerivWithinAt
      (fun y => q2Acc (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
        (instPieces i4 fixed remaining) side t p y)
      (q2Src (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
        (instPieces i4 fixed remaining) side p z t) (layerDomain side) z := by
  have h := (q2layerFTC side (c4StagePack_q2Src_continuousOn i4 fixed remaining side hp) hz).add_const
    (q2Mass (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      (instPieces i4 fixed remaining) side t p)
  simpa only [q2Acc, add_comm] using h
theorem c4StagePack_q2Acc_continuousOn
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {t p : ℝ}
    (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    ContinuousOn
      (fun z => q2Acc (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
        (instPieces i4 fixed remaining) side t p z) (layerDomain side) := by
  refine ((q2prim_continuousOn side
    (c4StagePack_q2Src_continuousOn i4 fixed remaining side hp)).const_add
    (q2Mass (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      (instPieces i4 fixed remaining) side t p)).congr ?_
  intro z hz
  simp only [q2Acc]
  exact add_comm _ _
theorem c4StagePack_q2U_continuousOn
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {t p : ℝ}
    (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    ContinuousOn
      (fun z => q2U (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
        (instPieces i4 fixed remaining) side t p z) (layerDomain side) := by
  refine (c4StagePack_q2Acc_continuousOn i4 fixed remaining side hp).div
    (c4StagePack_q2Phi_continuousOn i4 fixed remaining side hp) ?_
  intro z hz
  exact (c4StagePack_q2Phi_pos i4 fixed remaining side hz hp).ne'
theorem c4StagePack_q2W_deriv
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {z t p : ℝ}
    (hz : z ∈ layerDomain side) (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    HasDerivWithinAt
      (fun y => q2Bnd (P := P) (φm := φm) (φp := φp) (E := E) side t
          / q2Phi (P := P) (φm := φm) (φp := φp) side p 0 t
        + ∫ w in (0 : ℝ)..y, q2U (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
            (instPieces i4 fixed remaining) side t p w)
      (q2U (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
        (instPieces i4 fixed remaining) side t p z) (layerDomain side) z :=
  (q2layerFTC side (c4StagePack_q2U_continuousOn i4 fixed remaining side hp) hz).const_add _
theorem c4StagePack_q2Coef_deriv
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {z t p : ℝ}
    (hz : z ∈ layerDomain side) (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    HasDerivWithinAt (fun y => q2Coef (P := P) (φm := φm) (φp := φp) side p y t)
      (derivWithin (fun u => sideA P side u (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
          (outer φm φp side (P.x0 t) t + Q0cand P φm φp side z t p)
        * q2Phi (P := P) (φm := φm) (φp := φp) side p z t) (layerDomain side) z := by
  have i := SecondBarrierInputsC4.toSimple i4
  have hphase := (instLaws i4 fixed remaining).tube_inside t p hp
  cases side with
  | minus =>
    have h := layerCoef_hasDerivWithin_minus i t hphase hz
    simpa only [q2Coef, q2Phi, sideA, outer, layerDomain] using h
  | plus =>
    have h := layerCoef_hasDerivWithin_plus i t hphase hz
    simpa only [q2Coef, q2Phi, sideA, outer, layerDomain] using h
theorem c4StagePack_q2PhiU
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {t p z : ℝ}
    (hz : z ∈ layerDomain side) (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    q2Phi (P := P) (φm := φm) (φp := φp) side p z t
        * q2U (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
            (instPieces i4 fixed remaining) side t p z
      = q2Acc (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
          (instPieces i4 fixed remaining) side t p z :=
  mul_div_cancel₀ _ (c4StagePack_q2Phi_pos i4 fixed remaining side hz hp).ne'
theorem c4StagePack_q2cand_deriv_all
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {t p : ℝ}
    (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    ∀ z ∈ layerDomain side,
      HasDerivWithinAt
        (fun w => q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
          (instPieces i4 fixed remaining) side w t p)
        (q2Coef (P := P) (φm := φm) (φp := φp) side p z t
            * q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
                (instPieces i4 fixed remaining) side z t p
          + q2Acc (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
              (instPieces i4 fixed remaining) side t p z) (layerDomain side) z := by
  intro ξ hξ
  have hP : ∀ z ∈ layerDomain side,
      HasDerivWithinAt (fun y => q2Phi (P := P) (φm := φm) (φp := φp) side p y t)
        (q2Coef (P := P) (φm := φm) (φp := φp) side p z t
          * q2Phi (P := P) (φm := φm) (φp := φp) side p z t) (layerDomain side) z :=
    fun z hz => c4StagePack_q2Phi_deriv i4 fixed remaining side hz hp
  have hW : ∀ z ∈ layerDomain side,
      HasDerivWithinAt
        (fun y => q2Bnd (P := P) (φm := φm) (φp := φp) (E := E) side t
            / q2Phi (P := P) (φm := φm) (φp := φp) side p 0 t
          + ∫ w in (0 : ℝ)..y, q2U (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
              (instPieces i4 fixed remaining) side t p w)
        (q2U (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
          (instPieces i4 fixed remaining) side t p z) (layerDomain side) z :=
    fun z hz => c4StagePack_q2W_deriv i4 fixed remaining side hz hp
  have hΦU : ∀ z ∈ layerDomain side,
      q2Phi (P := P) (φm := φm) (φp := φp) side p z t
          * q2U (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
              (instPieces i4 fixed remaining) side t p z
        = q2Acc (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
            (instPieces i4 fixed remaining) side t p z :=
    fun z hz => c4StagePack_q2PhiU i4 fixed remaining side hz hp
  exact q2green_deriv_guard (J := layerDomain side)
    (Φ := fun z => q2Phi (P := P) (φm := φm) (φp := φp) side p z t)
    (a := fun z => q2Coef (P := P) (φm := φm) (φp := φp) side p z t)
    (A := fun z => q2Acc (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      (instPieces i4 fixed remaining) side t p z)
    (U := fun z => q2U (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      (instPieces i4 fixed remaining) side t p z)
    (W := fun z => q2Bnd (P := P) (φm := φm) (φp := φp) (E := E) side t
        / q2Phi (P := P) (φm := φm) (φp := φp) side p 0 t
      + ∫ w in (0 : ℝ)..z, q2U (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
          (instPieces i4 fixed remaining) side t p w)
    (Y := fun z => q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      (instPieces i4 fixed remaining) side z t p)
    (fun z hz => rfl) hΦU hP hW ξ hξ
theorem c4StagePack_q2cand_hasDerivWithinAt_xi
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {ξ t p : ℝ}
    (hξ : ξ ∈ layerDomain side) (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    HasDerivWithinAt
      (fun z => q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
        (instPieces i4 fixed remaining) side z t p)
      (q2Coef (P := P) (φm := φm) (φp := φp) side p ξ t
          * q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
              (instPieces i4 fixed remaining) side ξ t p
        + q2Acc (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
            (instPieces i4 fixed remaining) side t p ξ) (layerDomain side) ξ :=
  c4StagePack_q2cand_deriv_all i4 fixed remaining side hp ξ hξ
theorem c4StagePack_q2cand_hasDerivWithinAt_xixi
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {ξ t p : ℝ}
    (hξ : ξ ∈ layerDomain side) (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    HasDerivWithinAt
      (fun z => derivWithin
        (fun w => q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
          (instPieces i4 fixed remaining) side w t p) (layerDomain side) z)
      (derivWithin (fun u => sideA P side u (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
            (outer φm φp side (P.x0 t) t
              + Q0cand P φm φp side ξ t p)
          * q2Phi (P := P) (φm := φm) (φp := φp) side p ξ t
          * q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
              (instPieces i4 fixed remaining) side ξ t p
        + q2Coef (P := P) (φm := φm) (φp := φp) side p ξ t
            * (q2Coef (P := P) (φm := φm) (φp := φp) side p ξ t
                * q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
                    (instPieces i4 fixed remaining) side ξ t p
              + q2Acc (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
                  (instPieces i4 fixed remaining) side t p ξ)
        + q2Src (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
            (instPieces i4 fixed remaining) side p ξ t)
      (layerDomain side) ξ := by
  have hY1 := c4StagePack_q2cand_deriv_all (i4 := i4) (fixed := fixed) (remaining := remaining)
    (side := side) (t := t) (p := p) hp
  have hA : ∀ z ∈ layerDomain side,
      HasDerivWithinAt
        (fun y => q2Acc (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
          (instPieces i4 fixed remaining) side t p y)
        (q2Src (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
          (instPieces i4 fixed remaining) side p z t) (layerDomain side) z :=
    fun z hz => c4StagePack_q2Acc_deriv i4 fixed remaining side hz hp
  have hax : ∀ z ∈ layerDomain side,
      HasDerivWithinAt (fun y => q2Coef (P := P) (φm := φm) (φp := φp) side p y t)
        (derivWithin (fun u => sideA P side u (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
            (outer φm φp side (P.x0 t) t + Q0cand P φm φp side z t p)
          * q2Phi (P := P) (φm := φm) (φp := φp) side p z t) (layerDomain side) z :=
    fun z hz => c4StagePack_q2Coef_deriv i4 fixed remaining side hz hp
  exact q2Green_deriv_two (J := layerDomain side)
    (a := fun z => q2Coef (P := P) (φm := φm) (φp := φp) side p z t)
    (ax := fun z => derivWithin (fun u => sideA P side u (P.x0 t) t 0)
      (Icc P.stateLo P.stateHi) (outer φm φp side (P.x0 t) t + Q0cand P φm φp side z t p)
      * q2Phi (P := P) (φm := φm) (φp := φp) side p z t)
    (A := fun z => q2Acc (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      (instPieces i4 fixed remaining) side t p z)
    (H := fun z => q2Src (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      (instPieces i4 fixed remaining) side p z t)
    (Y := fun z => q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      (instPieces i4 fixed remaining) side z t p)
    (layerDomain_uniqueDiffOn side) hY1 hax hA ξ hξ
theorem q2green_layerOp_guard {J : Set ℝ} {a ax H A Y : ℝ → ℝ}
    (hJ : UniqueDiffOn ℝ J)
    (hY1 : ∀ z ∈ J, HasDerivWithinAt Y (a z * Y z + A z) J z)
    (hax : ∀ z ∈ J, HasDerivWithinAt a (ax z) J z)
    (hA : ∀ z ∈ J, HasDerivWithinAt A (H z) J z)
    {ξ : ℝ} (hξ : ξ ∈ J) :
    derivWithin (fun z => derivWithin Y J z) J ξ - a ξ * derivWithin Y J ξ - ax ξ * Y ξ = H ξ := by
  have h2 := q2Green_deriv_two (J := J) (a := a) (ax := ax) (A := A) (H := H) (Y := Y)
    hJ hY1 hax hA ξ hξ
  have h2' := h2.derivWithin (hJ ξ hξ)
  have h1' := (hY1 ξ hξ).derivWithin (hJ ξ hξ)
  rw [h2', h1']
  ring
theorem c4StagePack_q2cand_equation
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) {ξ t p : ℝ}
    (hξ : ξ ∈ layerDomain side) (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    layerLinearOp P φm φp (instPieces i4 fixed remaining) side
        (q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
          (instPieces i4 fixed remaining) side) ξ t p
      = q2Source P φm φp p₀ E (instPieces i4 fixed remaining) side ξ t p := by
  have hJ : UniqueDiffOn ℝ (layerDomain side) := layerDomain_uniqueDiffOn side
  have hY1 := c4StagePack_q2cand_deriv_all (i4 := i4) (fixed := fixed) (remaining := remaining)
    (side := side) (t := t) (p := p) hp
  have hA : ∀ z ∈ layerDomain side,
      HasDerivWithinAt
        (fun y => q2Acc (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
          (instPieces i4 fixed remaining) side t p y)
        (q2Src (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
          (instPieces i4 fixed remaining) side p z t) (layerDomain side) z :=
    fun z hz => c4StagePack_q2Acc_deriv i4 fixed remaining side hz hp
  have hax : ∀ z ∈ layerDomain side,
      HasDerivWithinAt (fun y => q2Coef (P := P) (φm := φm) (φp := φp) side p y t)
        (derivWithin (fun u => sideA P side u (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
            (outer φm φp side (P.x0 t) t + Q0cand P φm φp side z t p)
          * q2Phi (P := P) (φm := φm) (φp := φp) side p z t) (layerDomain side) z :=
    fun z hz => c4StagePack_q2Coef_deriv i4 fixed remaining side hz hp
  have hlay := q2green_layerOp_guard (J := layerDomain side)
    (a := fun z => q2Coef (P := P) (φm := φm) (φp := φp) side p z t)
    (ax := fun z => derivWithin (fun u => sideA P side u (P.x0 t) t 0)
      (Icc P.stateLo P.stateHi) (outer φm φp side (P.x0 t) t + Q0cand P φm φp side z t p)
      * q2Phi (P := P) (φm := φm) (φp := φp) side p z t)
    (A := fun z => q2Acc (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      (instPieces i4 fixed remaining) side t p z)
    (H := fun z => q2Src (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      (instPieces i4 fixed remaining) side p z t)
    (Y := fun z => q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      (instPieces i4 fixed remaining) side z t p)
    hJ hY1 hax hA hξ
  simpa only [layerLinearOp, q2Src, q2Coef, q2Phi, familyXi, familyXiXi, instPieces,
    c4StagePieces, StageScales.install] using hlay
theorem c4StagePack_q2cand_equation_piecesWithQ2
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (p2 : ℝ → ℝ) (q1 : Side → ℝ → Family) (delta : ℝ)
    (side : Side) {ξ t p : ℝ}
    (hξ : ξ ∈ layerDomain side) (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    layerLinearOp P φm φp
        (piecesWithQ2 (instPieces i4 fixed remaining)
          (q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
            (instPieces i4 fixed remaining)) p2 q1 delta) side
        (q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
          (instPieces i4 fixed remaining) side) ξ t p
      = q2Source P φm φp p₀ E
        (piecesWithQ2 (instPieces i4 fixed remaining)
          (q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
            (instPieces i4 fixed remaining)) p2 q1 delta) side ξ t p :=
  Q2_source_piecesWithQ2 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (instPieces i4 fixed remaining)
    (q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      (instPieces i4 fixed remaining)) p2 q1 delta
    (c4StagePack_q2cand_equation i4 fixed remaining side hξ hp)
end Rev128SecondOrderBarrier
