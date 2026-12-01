import SingularPerturbation.SecondOrder.Rev128SecP1C2
import SingularPerturbation.SecondOrder.Rev128SecQ0Tail

open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstJet DiplomPhysical.Pullback.FirstMatch
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable abbrev q0Hom := q0cand
noncomputable abbrev layerPhi (P : EquationData) (φm φp : Field) (side : Side) :=
  familyXi (layerDomain side) (Q0cand P φm φp side)
noncomputable def layerA (P : EquationData) (φm φp : Field) (side : Side) : Family := fun x t p =>
  phiA P (sideA P side) (outerT P φm φp side t + Q0cand P φm φp side x t p) t
noncomputable def layerAbar (P : EquationData) (φm φp : Field) (side : Side) (t : ℝ) :=
  phiA P (sideA P side) (outerT P φm φp side t) t
noncomputable def q0Part (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side) : Family := fun x t p =>
  muSide P φm φp E side (P.x0 t) t * layerPhi P φm φp side x t p *
    ∫ y in (0:ℝ)..x, (layerA P φm φp side y t p - layerAbar P φm φp side t) / layerPhi P φm φp side y t p
noncomputable def q0Full (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side) : Family := fun x t p =>
  q0Hom P φm φp E side x t p + q0Part P φm φp E side x t p
theorem q0Part_boundary (side : Side) (t p : ℝ) : q0Part P φm φp E side 0 t p = 0 := by simp [q0Part]
theorem q0Full_boundary (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {t p : ℝ}
    (hp : p ∈ Ioo (traceM P φm t) (traceP P φp t)) :
    q0Full P φm φp E side 0 t p = -muSide P φm φp E side (P.x0 t) t := by
  rw [q0Full,q0Part_boundary,add_zero]; exact q0cand_boundary i side t p hp.1 hp.2
theorem layerPhi_period (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (x t p : ℝ) :
    layerPhi P φm φp side x (t+P.T) p = layerPhi P φm φp side x t p := by
  unfold layerPhi familyXi; simp only [Q0cand_periodic i]
theorem layerPath_sub (side : Side) {x : ℝ} (hx : x ∈ layerDomain side) :
    Set.uIcc 0 x ⊆ layerDomain side := by
  cases side with
  | minus => change x ≤ 0 at hx; rw [uIcc_of_ge hx]; exact fun _ hy => hy.2
  | plus => change 0 ≤ x at hx; rw [uIcc_of_le hx]; exact fun _ hy => hy.1
theorem q0Full_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {x t p : ℝ}
    (hx : x ∈ layerDomain side) (hp : p ∈ Ioo (traceM P φm t) (traceP P φp t)) :
    q0Full P φm φp E side x (t+P.T) p = q0Full P φm φp E side x t p := by
  have he : outerT P φm φp side (t+P.T) = outerT P φm φp side t := outer_trace_periodic i side t
  have hper := sideA_periodicData i side
  have hb : layerAbar P φm φp side (t+P.T) = layerAbar P φm φp side t := by
    rw [layerAbar,he,layerAbar]; exact phiA_periodic i side hper (outerT_mem i side t) t
  unfold q0Full q0Hom q0Part
  have hm : muSide P φm φp E side (P.x0 (t+P.T)) (t+P.T) = muSide P φm φp E side (P.x0 t) t := muTrace_periodic i side t
  rw [q0cand_periodic i,hm,layerPhi_period i,_root_.add_right_inj]
  congr 1
  apply intervalIntegral.integral_congr
  intro y hy
  dsimp only
  rw [hb,layerPhi_period i,layerA,layerA,he,Q0cand_periodic i]
  unfold outerT
  rw [phiA_periodic i side hper (Ioo_subset_Icc_self (Q0cand_amp_mem i hp.1 hp.2 (layerPath_sub side hx hy))) t]
private def proj (side : Side) (x : ℝ) := match side with
  | .minus => min x 0
  | .plus => max x 0
private theorem layerFTC {f : ℝ → ℝ} (side : Side) (h : ContinuousOn f (layerDomain side)) {x : ℝ} (hx : x ∈ layerDomain side) :
    HasDerivWithinAt (fun x => ∫ y in (0:ℝ)..x, f y) (f x) (layerDomain side) x := by
  have hm (s : ℝ) : proj side s ∈ layerDomain side := by cases side <;> simp [proj,layerDomain]
  have hid (s : ℝ) (hs : s ∈ layerDomain side) : proj side s = s := by cases side <;> first | exact min_eq_left hs | exact max_eq_left hs
  have H : Continuous (fun s => f (proj side s)) := h.comp_continuous (by cases side <;> unfold proj <;> fun_prop) hm
  have d := intervalIntegral.integral_hasDerivAt_right (a := 0) (b := x) (H.intervalIntegrable _ _) H.stronglyMeasurable.stronglyMeasurableAtFilter H.continuousAt
  rw [hid x hx] at d
  apply d.hasDerivWithinAt.congr
  · intro z hz; exact intervalIntegral.integral_congr fun s hs => by rw [hid s (layerPath_sub side hz hs)]
  · exact intervalIntegral.integral_congr fun s hs => by rw [hid s (layerPath_sub side hx hs)]
noncomputable def layerAx (P : EquationData) (φm φp : Field) (side : Side) : Family := fun x t p =>
  derivWithin (fun s => sideA P side s (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
    (outerT P φm φp side t + Q0cand P φm φp side x t p) * layerPhi P φm φp side x t p
private theorem layerA_dx (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {x t p : ℝ} (hx : x ∈ layerDomain side)
    (hp : p ∈ Ioo (traceM P φm t) (traceP P φp t)) :
    HasDerivWithinAt (fun y => layerA P φm φp side y t p) (layerAx P φm φp side x t p) (layerDomain side) x := by
  cases side with
  | minus => exact layerCoef_hasDerivWithin_minus i t hp hx
  | plus => exact layerCoef_hasDerivWithin_plus i t hp hx
theorem q0Part_first (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {x t p r : ℝ}
    (ht : ∀ s z, |z-p₀ s| < r → traceM P φm s < z ∧ z < traceP P φp s)
    (hp : |p-p₀ t| < r) (hx : x ∈ layerDomain side)
    (hn : ∀ y ∈ layerDomain side, layerPhi P φm φp side y t p ≠ 0) :
    HasDerivWithinAt (fun y => q0Part P φm φp E side y t p)
      (layerA P φm φp side x t p * q0Part P φm φp E side x t p +
       muSide P φm φp E side (P.x0 t) t * (layerA P φm φp side x t p - layerAbar P φm φp side t)) (layerDomain side) x := by
  let A := fun y => layerA P φm φp side y t p
  let B := layerAbar P φm φp side t
  let F := fun y => layerPhi P φm φp side y t p
  let m := muSide P φm φp E side (P.x0 t) t
  have hphase := ht t p hp
  have hc := Q0cand_familyClass i ht side
  have hd (y : ℝ) (hy : y ∈ layerDomain side) : HasDerivWithinAt F (A y * F y) (layerDomain side) y := by
    have hh := hc.has_xixi y t p hy hp
    rw [Q0cand_ode i side y t p hy hphase.1 hphase.2] at hh
    exact hh
  have hF : ContinuousOn F (layerDomain side) := fun y hy => (hd y hy).continuousWithinAt
  have hA : ContinuousOn A (layerDomain side) := fun _ hy => (layerA_dx i side hy hphase).continuousWithinAt
  have hI := layerFTC side ((hA.sub (continuousOn_const (c := B))).div hF hn) hx
  have h := ((hd x hx).const_mul m).mul hI
  change HasDerivWithinAt _ (A x * (m * F x * _) + m * (A x - B)) _ _
  convert h using 1
  · rfl
  · change A x * (m * F x * (∫ y in (0:ℝ)..x, (A y - B) / F y)) + m * (A x - B) =
        m * (A x * F x) * (∫ y in (0:ℝ)..x, (A y - B) / F y) + m * F x * ((A x - B) / F x)
    generalize (∫ y in (0:ℝ)..x, (A y - B) / F y) = I
    have hne : F x ≠ 0 := hn x hx
    field_simp [hne]
theorem q0Full_equations (i : SecondBarrierInputsSimple P φm φp p₀ E) (D : Pieces)
    (hQ : ∀ side, D.Q0 side = Q0cand P φm φp side) :
    ∃ r > 0, ∀ side x t p, x ∈ layerDomain side → |p-p₀ t| < r →
      let m := fun s => muSide P φm φp E side (P.x0 s) s
      layerLinearOp P φm φp D side (q0Full P φm φp E side) x t p = m t * layerAx P φm φp side x t p ∧
      layerLinearOp P φm φp D side (fun y s q => m s + q0Full P φm φp E side y s q) x t p = 0 := by
  obtain ⟨q,q',_,r,hq,hq',hg,_,hr,ht,_⟩ := exists_layer_tail_data i
  refine ⟨min r (min (q/2) (q'/2)),lt_min hr (lt_min (half_pos hq) (half_pos hq')),?_⟩
  intro side x t p hx hp
  have hpr := hp.trans_le (min_le_left _ _)
  have hphase := ht t p hpr
  let J := layerDomain side
  let m := muSide P φm φp E side (P.x0 t) t
  let A := fun y => layerA P φm φp side y t p
  let B := layerAbar P φm φp side t
  let Ax := fun y => layerAx P φm φp side y t p
  let F := fun y => q0Full P φm φp E side y t p
  let v := fun y => A y * F y + m * (A y - B)
  have hF y (hy : y ∈ J) : HasDerivWithinAt F (v y) J y := by
    have hpart := q0Part_first i side ht hpr hy (fun z hz => (familyXi_Q0cand_pos i hq hq' hg ht hp side hz).ne')
    have hhom : HasDerivWithinAt (fun z => familyP (Q0cand P φm φp side) z t p)
        (A y * familyP (Q0cand P φm φp side) y t p) J y := by
      cases side with
      | minus => exact pDeriv_Q0_hasDerivWithin_minus i t hphase hy
      | plus => exact pDeriv_Q0_hasDerivWithin_plus i t hphase hy
    have hh := (hhom.const_mul (-m)).add hpart
    convert hh using 1
    · rfl
    · dsimp [v,F,q0Full,q0Hom,q0cand,m,A,B]; ring
  have hv : HasDerivWithinAt v (Ax x * F x + A x * v x + m * Ax x) J x :=
    ((layerA_dx i side hx hphase).mul (hF x hx)).add (((layerA_dx i side hx hphase).sub_const B).const_mul m)
  have L (g : Family) (h : ∀ y ∈ J, HasDerivWithinAt (fun z => g z t p) (v y) J y) :
      layerLinearOp P φm φp D side g x t p = Ax x * F x + A x * v x + m * Ax x - A x * v x - Ax x * g x t p := by
    have heq y (hy : y ∈ J) : familyXi J g y t p = v y := (h y hy).derivWithin (layerDomain_uniqueDiff side hy)
    have h2 : familyXiXi J g x t p = Ax x * F x + A x * v x + m * Ax x :=
      (hv.congr (fun y hy => heq y hy) (heq x hx)).derivWithin (layerDomain_uniqueDiff side hx)
    unfold layerLinearOp; rw [hQ]; change familyXiXi J g x t p - A x * familyXi J g x t p - Ax x * g x t p = _
    rw [h2,heq x hx]
  constructor
  · rw [L _ hF]; dsimp only [F,m,Ax]; ring
  · rw [L _ (fun y hy => (hF y hy).const_add m)]; dsimp only [F,m,Ax]; ring
end Rev128SecondOrderBarrier
