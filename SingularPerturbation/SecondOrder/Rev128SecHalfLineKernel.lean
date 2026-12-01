import SingularPerturbation.SecondOrder.Rev128SecFamSide

set_option autoImplicit false
open Set Filter
open MeasureTheory
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.HalfLineResponse
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def xi2 (J : Set ℝ) (F : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun ξ t => derivWithin (fun z => F z t) J ξ
noncomputable def xi2xi2 (J : Set ℝ) (F : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  xi2 J (xi2 J F)
theorem familyXi_two (J : Set ℝ) (F : ℝ → ℝ → ℝ) (p ξ t : ℝ) :
    familyXi J (fun ξ t _ => F ξ t) ξ t p = xi2 J F ξ t := rfl
theorem familyXiXi_two (J : Set ℝ) (F : ℝ → ℝ → ℝ) (p ξ t : ℝ) :
    familyXiXi J (fun ξ t _ => F ξ t) ξ t p = xi2xi2 J F ξ t := rfl
noncomputable def layerOp (J : Set ℝ) (a ax : ℝ → ℝ → ℝ) (Y : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun ξ t => xi2xi2 J Y ξ t - a ξ t * xi2 J Y ξ t - ax ξ t * Y ξ t
theorem layerLinearOp_eq_layerOp (D : Pieces) (side : Side) (Y : Family) (ξ t p : ℝ) :
    layerLinearOp P φm φp D side Y ξ t p
      = layerOp (layerDomain side)
          (fun ξ t => sideA P side (outer φm φp side (P.x0 t) t + D.Q0 side ξ t p)
            (P.x0 t) t 0)
          (fun ξ t => derivWithin (fun z => sideA P side z (P.x0 t) t 0)
            (Icc P.stateLo P.stateHi) (outer φm φp side (P.x0 t) t + D.Q0 side ξ t p)
            * familyXi (layerDomain side) (D.Q0 side) ξ t p)
          (fun ξ t => Y ξ t p) ξ t := by
  simp only [layerLinearOp, layerOp, xi2, xi2xi2, familyXi, familyXiXi]
theorem outwardY_layerOp {b bx H : ℝ → ℝ → ℝ} {d : ℝ → ℝ} {T B k : ℝ}
    (cb : ContinuousOn (Function.uncurry b) halfStrip)
    (ch : ContinuousOn (Function.uncurry H) halfStrip) (cd : Continuous d)
    (pb : ∀ x ≥ 0, Function.Periodic (b x) T) (ph : ∀ x ≥ 0, Function.Periodic (H x) T)
    (pd : Function.Periodic d T)
    (db : ∀ t x, 0 ≤ x → HasDerivWithinAt (fun z => b z t) (bx x t) (Ici 0) x)
    (hk : 0 < k) (bd : ∀ t x, 0 ≤ x → |H x t| ≤ B * Real.exp (-k * x)) :
    ∀ t ξ, 0 ≤ ξ → layerOp (Ici 0) b bx (outwardY b H d) ξ t = H ξ t := by
  intro t ξ hξ
  obtain ⟨_, _, _, _, jets⟩ := outward_jet cb ch cd pb ph pd db hk bd
  obtain ⟨hY, hV⟩ := jets t ξ hξ
  have hxi : xi2 (Ici 0) (outwardY b H d) ξ t = outwardV b H d ξ t :=
    hY.derivWithin (uniqueDiffWithinAt_Ici_zero hξ)
  have hEq : ∀ z ∈ Ici (0 : ℝ),
      xi2 (Ici 0) (outwardY b H d) z t = outwardV b H d z t := by
    intro z hz
    exact (jets t z hz).1.derivWithin (uniqueDiffWithinAt_Ici_zero hz)
  have h2 : HasDerivWithinAt (fun z => xi2 (Ici 0) (outwardY b H d) z t)
      (bx ξ t * outwardY b H d ξ t + b ξ t * outwardV b H d ξ t + H ξ t) (Ici 0) ξ :=
    hV.congr hEq (hEq ξ hξ)
  have hxixi : xi2xi2 (Ici 0) (outwardY b H d) ξ t
      = bx ξ t * outwardY b H d ξ t + b ξ t * outwardV b H d ξ t + H ξ t :=
    h2.derivWithin (uniqueDiffWithinAt_Ici_zero hξ)
  simp only [layerOp, hxi, hxixi]
  ring
theorem leftY_layerOp {a ax H : ℝ → ℝ → ℝ} {d : ℝ → ℝ} {T B k : ℝ}
    (ca : ContinuousOn (Function.uncurry a) leftStrip)
    (ch : ContinuousOn (Function.uncurry H) leftStrip) (cd : Continuous d)
    (pa : ∀ ξ ≤ 0, Function.Periodic (a ξ) T) (ph : ∀ ξ ≤ 0, Function.Periodic (H ξ) T)
    (pd : Function.Periodic d T)
    (da : ∀ t ξ, ξ ≤ 0 → HasDerivWithinAt (fun z => a z t) (ax ξ t) (Iic 0) ξ)
    (hk : 0 < k) (bd : ∀ t ξ, ξ ≤ 0 → |H ξ t| ≤ B * Real.exp (-k * |ξ|)) :
    ∀ t ξ, ξ ≤ 0 → layerOp (Iic 0) a ax (leftY a H d) ξ t = H ξ t := by
  intro t ξ hξ
  obtain ⟨_, _, _, _, jets⟩ := left_jet ca ch cd pa ph pd da hk bd
  obtain ⟨hY, hV⟩ := jets t ξ hξ
  have hxi : xi2 (Iic 0) (leftY a H d) ξ t = leftV a H d ξ t :=
    hY.derivWithin (uniqueDiffWithinAt_Iic_zero hξ)
  have hEq : ∀ z ∈ Iic (0 : ℝ), xi2 (Iic 0) (leftY a H d) z t = leftV a H d z t := by
    intro z hz
    exact (jets t z hz).1.derivWithin (uniqueDiffWithinAt_Iic_zero hz)
  have h2 : HasDerivWithinAt (fun z => xi2 (Iic 0) (leftY a H d) z t)
      (ax ξ t * leftY a H d ξ t + a ξ t * leftV a H d ξ t + H ξ t) (Iic 0) ξ :=
    hV.congr hEq (hEq ξ hξ)
  have hxixi : xi2xi2 (Iic 0) (leftY a H d) ξ t
      = ax ξ t * leftY a H d ξ t + a ξ t * leftV a H d ξ t + H ξ t :=
    h2.derivWithin (uniqueDiffWithinAt_Iic_zero hξ)
  simp only [layerOp, hxi, hxixi]
  ring
theorem outwardY_value {b bx H : ℝ → ℝ → ℝ} {d : ℝ → ℝ} {T B k : ℝ}
    (cb : ContinuousOn (Function.uncurry b) halfStrip)
    (ch : ContinuousOn (Function.uncurry H) halfStrip) (cd : Continuous d)
    (pb : ∀ x ≥ 0, Function.Periodic (b x) T) (ph : ∀ x ≥ 0, Function.Periodic (H x) T)
    (pd : Function.Periodic d T)
    (db : ∀ t x, 0 ≤ x → HasDerivWithinAt (fun z => b z t) (bx x t) (Ici 0) x)
    (hk : 0 < k) (bd : ∀ t x, 0 ≤ x → |H x t| ≤ B * Real.exp (-k * x)) :
    ∀ t, outwardY b H d 0 t = d t := by
  intro t
  obtain ⟨_, _, _, anchor, _⟩ := outward_jet cb ch cd pb ph pd db hk bd
  exact (anchor t).1
theorem outwardV_value {b bx H : ℝ → ℝ → ℝ} {d : ℝ → ℝ} {T B k : ℝ}
    (cb : ContinuousOn (Function.uncurry b) halfStrip)
    (ch : ContinuousOn (Function.uncurry H) halfStrip) (cd : Continuous d)
    (pb : ∀ x ≥ 0, Function.Periodic (b x) T) (ph : ∀ x ≥ 0, Function.Periodic (H x) T)
    (pd : Function.Periodic d T)
    (db : ∀ t x, 0 ≤ x → HasDerivWithinAt (fun z => b z t) (bx x t) (Ici 0) x)
    (hk : 0 < k) (bd : ∀ t x, 0 ≤ x → |H x t| ≤ B * Real.exp (-k * x)) :
    ∀ t, outwardV b H d 0 t = b 0 t * d t - ∫ z in Ioi (0 : ℝ), H z t := by
  intro t
  obtain ⟨_, _, _, anchor, _⟩ := outward_jet cb ch cd pb ph pd db hk bd
  exact (anchor t).2
theorem outward_field {b bx H : ℝ → ℝ → ℝ} {d : ℝ → ℝ} {T B k : ℝ}
    (cb : ContinuousOn (Function.uncurry b) halfStrip)
    (ch : ContinuousOn (Function.uncurry H) halfStrip) (cd : Continuous d)
    (pb : ∀ x ≥ 0, Function.Periodic (b x) T) (ph : ∀ x ≥ 0, Function.Periodic (H x) T)
    (pd : Function.Periodic d T)
    (db : ∀ t x, 0 ≤ x → HasDerivWithinAt (fun z => b z t) (bx x t) (Ici 0) x)
    (hk : 0 < k) (bd : ∀ t x, 0 ≤ x → |H x t| ≤ B * Real.exp (-k * x)) :
    DiplomPhysical.Pullback.FirstMatch.Field (Ici 0) T (outwardY b H d) ∧
      DiplomPhysical.Pullback.FirstMatch.Field (Ici 0) T (outwardV b H d) := by
  obtain ⟨hY, hV, per, _, _⟩ := outward_jet cb ch cd pb ph pd db hk bd
  exact ⟨⟨hY, fun x hx => (per x hx).1⟩, ⟨hV, fun x hx => (per x hx).2⟩⟩
theorem left_field {a ax H : ℝ → ℝ → ℝ} {d : ℝ → ℝ} {T B k : ℝ}
    (ca : ContinuousOn (Function.uncurry a) leftStrip)
    (ch : ContinuousOn (Function.uncurry H) leftStrip) (cd : Continuous d)
    (pa : ∀ ξ ≤ 0, Function.Periodic (a ξ) T) (ph : ∀ ξ ≤ 0, Function.Periodic (H ξ) T)
    (pd : Function.Periodic d T)
    (da : ∀ t ξ, ξ ≤ 0 → HasDerivWithinAt (fun z => a z t) (ax ξ t) (Iic 0) ξ)
    (hk : 0 < k) (bd : ∀ t ξ, ξ ≤ 0 → |H ξ t| ≤ B * Real.exp (-k * |ξ|)) :
    DiplomPhysical.Pullback.FirstMatch.Field (Iic 0) T (leftY a H d) ∧
      DiplomPhysical.Pullback.FirstMatch.Field (Iic 0) T (leftV a H d) := by
  obtain ⟨hY, hV, per, _, _⟩ := left_jet ca ch cd pa ph pd da hk bd
  exact ⟨⟨hY, fun x hx => (per x hx).1⟩, ⟨hV, fun x hx => (per x hx).2⟩⟩
theorem leftY_value {a ax H : ℝ → ℝ → ℝ} {d : ℝ → ℝ} {T B k : ℝ}
    (ca : ContinuousOn (Function.uncurry a) leftStrip)
    (ch : ContinuousOn (Function.uncurry H) leftStrip) (cd : Continuous d)
    (pa : ∀ ξ ≤ 0, Function.Periodic (a ξ) T) (ph : ∀ ξ ≤ 0, Function.Periodic (H ξ) T)
    (pd : Function.Periodic d T)
    (da : ∀ t ξ, ξ ≤ 0 → HasDerivWithinAt (fun z => a z t) (ax ξ t) (Iic 0) ξ)
    (hk : 0 < k) (bd : ∀ t ξ, ξ ≤ 0 → |H ξ t| ≤ B * Real.exp (-k * |ξ|)) :
    ∀ t, leftY a H d 0 t = d t := by
  intro t
  obtain ⟨_, _, _, anchor, _⟩ := left_jet ca ch cd pa ph pd da hk bd
  exact (anchor t).1
end Rev128SecondOrderBarrier
