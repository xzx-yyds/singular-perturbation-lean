import SingularPerturbation.SecondOrder.Rev128SecHalfLineKernel

set_option autoImplicit false
open Set Filter
open MeasureTheory
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.HalfLineResponse
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {Qm Qp : Field}
theorem fixedLayer1_zero_minus (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (q : DiplomPhysical.Pullback.FirstMatch.Fixed P φm φp p₀ Qm Qp) (t : ℝ) :
    fixedLayer1 P φm φp Qm Qp E .minus 0 t
      = -regular1 P φm φp E .minus (P.x0 t) t + p1 P φm φp Qm Qp E t := by
  have hv := DiplomPhysical.Pullback.ProtoR23.interface_value_left i.toInputs q t
  have hr := DiplomPhysical.Pullback.ProtoR23.regM_interface P φm E t
  simp only [fixedLayer1, regular1, p1, DiplomPhysical.Pullback.ProtoR23.QlayM,
    DiplomPhysical.Pullback.ProtoR23.regM, DiplomPhysical.Pullback.FirstMatch.physicalLevel] at hv hr ⊢
  linarith
theorem fixedLayer1_zero_plus (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (q : DiplomPhysical.Pullback.FirstMatch.Fixed P φm φp p₀ Qm Qp) (t : ℝ) :
    fixedLayer1 P φm φp Qm Qp E .plus 0 t
      = -regular1 P φm φp E .plus (P.x0 t) t + p1 P φm φp Qm Qp E t := by
  have hv := DiplomPhysical.Pullback.ProtoR23.interface_value_right i.toInputs q t
  have hr := DiplomPhysical.Pullback.ProtoR23.regP_interface P φp E t
  simp only [fixedLayer1, regular1, p1, DiplomPhysical.Pullback.ProtoR23.QlayP,
    DiplomPhysical.Pullback.ProtoR23.regP, DiplomPhysical.Pullback.FirstMatch.physicalLevel] at hv hr ⊢
  linarith
theorem familyP_minus_eq (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ) {p : ℝ}
    (hp : p ∈ Ioo (φm (P.x0 t) t) (φp (P.x0 t) t)) :
    ∀ ξ ≤ 0, familyP (Q0cand P φm φp .minus) ξ t p
      = Diplom.FF (sideCoeff P .minus t) (φm (P.x0 t) t)
          (φm (P.x0 t) t + Q0cand P φm φp .minus ξ t p)
        / Diplom.FF (sideCoeff P .minus t) (φm (P.x0 t) t) p := by
  intro ξ hξ
  have hc := famCoreM i t
  have hb := hc.famQ0_parameter_bridge (p := p) hp hξ
  have hxi := (hc.famQ0_hasDerivAt (p := p) hp hξ).deriv
  have hzero : deriv (fun y => famQ0 (sideCoeff P .minus t) (φm (P.x0 t) t) (φp (P.x0 t) t) y p) 0
      = Diplom.FF (sideCoeff P .minus t) (φm (P.x0 t) t) p := hc.famQ0_deriv_zero hp
  simp only [familyP, Q0cand]
  rw [hb, hxi, hzero]
noncomputable def layerCoef (P : EquationData) (side : Side) (Q : Family) (t p : ℝ) :
    ℝ → ℝ → ℝ :=
  fun ξ _ => sideA P side (outer φm φp side (P.x0 t) t + Q ξ t p) (P.x0 t) t 0
noncomputable def layerCoefXi (P : EquationData) (side : Side) (Q : Family) (t p : ℝ) :
    ℝ → ℝ → ℝ :=
  fun ξ _ => derivWithin (fun z => sideA P side z (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
    (outer φm φp side (P.x0 t) t + Q ξ t p) * familyXi (layerDomain side) Q ξ t p
theorem pDeriv_Q0_hasDerivWithin_minus (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ)
    {p : ℝ} (hp : p ∈ Ioo (φm (P.x0 t) t) (φp (P.x0 t) t)) {ξ : ℝ} (hξ : ξ ≤ 0) :
    HasDerivWithinAt (fun z => familyP (Q0cand P φm φp .minus) z t p)
      (P.Am (φm (P.x0 t) t + Q0cand P φm φp .minus ξ t p) (P.x0 t) t 0
        * familyP (Q0cand P φm φp .minus) ξ t p) (Iic 0) ξ := by
  have hc := famCoreM i t
  set Φ : ℝ → ℝ := fun u => Diplom.FF (sideCoeff P .minus t) (φm (P.x0 t) t) u with hΦdef
  have hΦpos : 0 < Φ p := hc.phi_pos ⟨hp.1, hp.2.le⟩
  have hnum : HasDerivWithinAt (fun z => Φ (φm (P.x0 t) t + Q0cand P φm φp .minus z t p))
      (sideCoeff P .minus t (φm (P.x0 t) t + Q0cand P φm φp .minus ξ t p)
        * Φ (φm (P.x0 t) t + Q0cand P φm φp .minus ξ t p)) (Iic 0) ξ := by
    have hinner : HasDerivWithinAt (fun z => φm (P.x0 t) t + Q0cand P φm φp .minus z t p)
        (Φ (φm (P.x0 t) t + Q0cand P φm φp .minus ξ t p)) (Iic 0) ξ := by
      have h0 := (hc.famQ0_hasDerivAt (p := p) hp hξ).const_add (φm (P.x0 t) t)
      have h1 : Diplom.FF (sideCoeff P .minus t) (φm (P.x0 t) t)
          (φm (P.x0 t) t + famQ0 (sideCoeff P .minus t) (φm (P.x0 t) t) (φp (P.x0 t) t) ξ p)
          = Φ (φm (P.x0 t) t + Q0cand P φm φp .minus ξ t p) := by
        simp only [hΦdef, Q0cand]
      rw [← h1]
      exact h0.hasDerivWithinAt
    exact (Diplom.FF_hasDerivAt (sideCoeff P .minus t) (φm (P.x0 t) t) _ (sideCoeff_continuous i .minus t)).comp_hasDerivWithinAt ξ hinner
  have hdiv := hnum.div_const (Φ p)
  have hEq : ∀ z ∈ Iic (0 : ℝ), familyP (Q0cand P φm φp .minus) z t p
      = Φ (φm (P.x0 t) t + Q0cand P φm φp .minus z t p) / Φ p := by
    intro z hz
    have h := familyP_minus_eq i t hp z hz
    simpa only [hΦdef] using h
  have hmain : HasDerivWithinAt (fun z => familyP (Q0cand P φm φp .minus) z t p)
      (sideCoeff P .minus t (φm (P.x0 t) t + Q0cand P φm φp .minus ξ t p)
        * Φ (φm (P.x0 t) t + Q0cand P φm φp .minus ξ t p) / Φ p) (Iic 0) ξ :=
    hdiv.congr hEq (hEq ξ hξ)
  have hqmem : Q0cand P φm φp .minus ξ t p ∈ Ioc 0 (φp (P.x0 t) t - φm (P.x0 t) t) := by
    simpa only [Q0cand] using hc.famQ0_mem (p := p) hp hξ
  have hφ := rangeM i t
  have hφp := rangeP i t
  have huI : φm (P.x0 t) t + Q0cand P φm φp .minus ξ t p ∈ Icc P.stateLo P.stateHi :=
    ⟨by linarith [hqmem.1, hφ.1], by linarith [hqmem.2, hφp.2]⟩
  have hclamp : sideCoeff P .minus t (φm (P.x0 t) t + Q0cand P φm φp .minus ξ t p)
      = P.Am (φm (P.x0 t) t + Q0cand P φm φp .minus ξ t p) (P.x0 t) t 0 := by
    simp only [sideCoeff, sideSlice, clampState_eq P huI]
  have hval : sideCoeff P .minus t (φm (P.x0 t) t + Q0cand P φm φp .minus ξ t p)
        * Φ (φm (P.x0 t) t + Q0cand P φm φp .minus ξ t p) / Φ p
      = P.Am (φm (P.x0 t) t + Q0cand P φm φp .minus ξ t p) (P.x0 t) t 0
        * familyP (Q0cand P φm φp .minus) ξ t p := by
    rw [hclamp, hEq ξ hξ]
    ring
  rw [hval] at hmain
  exact hmain
theorem familyXi_Q0cand_minus (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ) {p : ℝ}
    (hp : p ∈ Ioo (φm (P.x0 t) t) (φp (P.x0 t) t)) {ξ : ℝ} (hξ : ξ ≤ 0) :
    familyXi (Iic 0) (Q0cand P φm φp .minus) ξ t p
      = Diplom.FF (sideCoeff P .minus t) (φm (P.x0 t) t)
          (φm (P.x0 t) t + Q0cand P φm φp .minus ξ t p) := by
  simp only [familyXi, Q0cand]
  rw [derivWithin_Iic_eq_of_hasDerivAt hξ ((famCoreM i t).famQ0_hasDerivAt (p := p) hp hξ)]
theorem layerCoef_hasDerivWithin_minus (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ)
    {p : ℝ} (hp : p ∈ Ioo (φm (P.x0 t) t) (φp (P.x0 t) t)) {ξ : ℝ} (hξ : ξ ≤ 0) :
    HasDerivWithinAt (fun z => P.Am (φm (P.x0 t) t + Q0cand P φm φp .minus z t p) (P.x0 t) t 0)
      (derivWithin (fun y => P.Am y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
        (φm (P.x0 t) t + Q0cand P φm φp .minus ξ t p)
        * familyXi (Iic 0) (Q0cand P φm φp .minus) ξ t p) (Iic 0) ξ := by
  have hc := famCoreM i t
  have hφ := rangeM i t
  have hφp := rangeP i t
  have hqmem : Q0cand P φm φp .minus ξ t p ∈ Ioc 0 (φp (P.x0 t) t - φm (P.x0 t) t) := by
    simpa only [Q0cand] using hc.famQ0_mem (p := p) hp hξ
  have hqle : Q0cand P φm φp .minus ξ t p ≤ p - φm (P.x0 t) t := by
    simpa only [Q0cand] using hc.famQ0_le (p := p) hp hξ
  have huIoo : φm (P.x0 t) t + Q0cand P φm φp .minus ξ t p ∈ Ioo P.stateLo P.stateHi :=
    ⟨by linarith [hqmem.1, hφ.1], by linarith [hqle, hp.2, hφp.2]⟩

  have hderivA : HasDerivAt (fun y => P.Am y (P.x0 t) t 0)
      (derivWithin (fun y => P.Am y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
        (φm (P.x0 t) t + Q0cand P φm φp .minus ξ t p)) (φm (P.x0 t) t + Q0cand P φm φp .minus ξ t p) := by
    have hcd := (sideSlice_contDiffOn i .minus t).contDiffAt (s := Icc P.stateLo P.stateHi)
      (Icc_mem_nhds huIoo.1 huIoo.2)
    have hd : DifferentiableAt ℝ (sideSlice P .minus t)
        (φm (P.x0 t) t + Q0cand P φm φp .minus ξ t p) := hcd.differentiableAt (by norm_num)
    have hmem : Icc P.stateLo P.stateHi ∈
        𝓝 (φm (P.x0 t) t + Q0cand P φm φp .minus ξ t p) := Icc_mem_nhds huIoo.1 huIoo.2
    have hval : deriv (sideSlice P .minus t) (φm (P.x0 t) t + Q0cand P φm φp .minus ξ t p)
        = derivWithin (fun y => P.Am y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
            (φm (P.x0 t) t + Q0cand P φm φp .minus ξ t p) := by
      simp only [sideSlice]
      exact (derivWithin_of_mem_nhds hmem).symm
    have hd' : HasDerivAt (sideSlice P .minus t)
        (derivWithin (fun y => P.Am y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
          (φm (P.x0 t) t + Q0cand P φm φp .minus ξ t p))
        (φm (P.x0 t) t + Q0cand P φm φp .minus ξ t p) := by
      have h := hd.hasDerivAt
      rwa [hval] at h
    simpa only [sideSlice] using hd'

  have hinner : HasDerivWithinAt (fun z => φm (P.x0 t) t + Q0cand P φm φp .minus z t p)
      (familyXi (Iic 0) (Q0cand P φm φp .minus) ξ t p) (Iic 0) ξ := by
    have h0 := (hc.famQ0_hasDerivAt (p := p) hp hξ).const_add (φm (P.x0 t) t)
    have hval : Diplom.FF (sideCoeff P .minus t) (φm (P.x0 t) t)
        (φm (P.x0 t) t + famQ0 (sideCoeff P .minus t) (φm (P.x0 t) t) (φp (P.x0 t) t) ξ p)
        = familyXi (Iic 0) (Q0cand P φm φp .minus) ξ t p := by
      simpa only [Q0cand] using (familyXi_Q0cand_minus i t hp hξ).symm
    rw [hval] at h0
    simpa only [Q0cand] using h0.hasDerivWithinAt
  simpa only [Function.comp_def, sideSlice] using hderivA.comp_hasDerivWithinAt ξ hinner
theorem pDeriv_Q0_layerOp_minus (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ) {p : ℝ}
    (hp : p ∈ Ioo (φm (P.x0 t) t) (φp (P.x0 t) t)) {ξ : ℝ} (hξ : ξ ≤ 0) :
    layerOp (Iic 0)
      (fun z _ => P.Am (φm (P.x0 t) t + Q0cand P φm φp .minus z t p) (P.x0 t) t 0)
      (fun z _ => derivWithin (fun y => P.Am y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
        (φm (P.x0 t) t + Q0cand P φm φp .minus z t p)
        * familyXi (Iic 0) (Q0cand P φm φp .minus) z t p)
      (fun z _ => familyP (Q0cand P φm φp .minus) z t p) ξ 0 = 0 := by
  have hy := pDeriv_Q0_hasDerivWithin_minus i t hp hξ
  have hEq : ∀ z ∈ Iic (0 : ℝ),
      derivWithin (fun w => familyP (Q0cand P φm φp .minus) w t p) (Iic 0) z
        = P.Am (φm (P.x0 t) t + Q0cand P φm φp .minus z t p) (P.x0 t) t 0
          * familyP (Q0cand P φm φp .minus) z t p := by
    intro z hz
    exact (pDeriv_Q0_hasDerivWithin_minus i t hp hz).derivWithin (uniqueDiffWithinAt_Iic_zero hz)
  have hAy := (layerCoef_hasDerivWithin_minus i t hp hξ).mul hy
  have h2 : HasDerivWithinAt
      (fun z => derivWithin (fun w => familyP (Q0cand P φm φp .minus) w t p) (Iic 0) z)
      (derivWithin (fun y => P.Am y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
          (φm (P.x0 t) t + Q0cand P φm φp .minus ξ t p)
          * familyXi (Iic 0) (Q0cand P φm φp .minus) ξ t p
        * familyP (Q0cand P φm φp .minus) ξ t p
        + P.Am (φm (P.x0 t) t + Q0cand P φm φp .minus ξ t p) (P.x0 t) t 0
          * (P.Am (φm (P.x0 t) t + Q0cand P φm φp .minus ξ t p) (P.x0 t) t 0
            * familyP (Q0cand P φm φp .minus) ξ t p)) (Iic 0) ξ :=
    hAy.congr hEq (hEq ξ hξ)
  have hxi' : derivWithin (fun z => derivWithin (fun w => familyP (Q0cand P φm φp .minus) w t p)
        (Iic 0) z) (Iic 0) ξ
      = derivWithin (fun y => P.Am y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
          (φm (P.x0 t) t + Q0cand P φm φp .minus ξ t p)
          * familyXi (Iic 0) (Q0cand P φm φp .minus) ξ t p
          * familyP (Q0cand P φm φp .minus) ξ t p
        + P.Am (φm (P.x0 t) t + Q0cand P φm φp .minus ξ t p) (P.x0 t) t 0
          * (P.Am (φm (P.x0 t) t + Q0cand P φm φp .minus ξ t p) (P.x0 t) t 0
            * familyP (Q0cand P φm φp .minus) ξ t p) :=
    h2.derivWithin (uniqueDiffWithinAt_Iic_zero hξ)
  have h1 : derivWithin (fun z => familyP (Q0cand P φm φp .minus) z t p) (Iic 0) ξ
      = P.Am (φm (P.x0 t) t + Q0cand P φm φp .minus ξ t p) (P.x0 t) t 0
        * familyP (Q0cand P φm φp .minus) ξ t p :=
    hEq ξ hξ
  simp only [layerOp, xi2, xi2xi2]
  rw [hxi', h1]
  ring
theorem layerCoef_Q0_p0 (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (q : DiplomPhysical.Pullback.FirstMatch.Fixed P φm φp p₀ Qm Qp) (t : ℝ) {z : ℝ}
    (hz : z ≤ 0) :
    P.Am (φm (P.x0 t) t + Q0cand P φm φp .minus z t (p₀ t)) (P.x0 t) t 0
      = DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm Qm z t := by
  have h := (Q0cand_identify i q z t).1 hz
  simp only [DiplomPhysical.Pullback.FirstMatch.layerA, h]
theorem familyXi_Q0_p0 (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (q : DiplomPhysical.Pullback.FirstMatch.Fixed P φm φp p₀ Qm Qp) (t : ℝ) {z : ℝ}
    (hz : z ≤ 0) :
    familyXi (Iic 0) (Q0cand P φm φp .minus) z t (p₀ t)
      = deriv (fun w => Qm w t) z := by
  have hEq : ∀ w ∈ Iic (0 : ℝ), Q0cand P φm φp .minus w t (p₀ t) = Qm w t := by
    intro w hw
    exact (Q0cand_identify i q w t).1 hw
  have h1 : derivWithin (fun w => Q0cand P φm φp .minus w t (p₀ t)) (Iic 0) z
      = derivWithin (fun w => Qm w t) (Iic 0) z := derivWithin_congr hEq (hEq z hz)
  have h2 : derivWithin (fun w => Qm w t) (Iic 0) z = deriv (fun w => Qm w t) z := by
    rw [derivWithin_Iic_eq_of_hasDerivAt hz ((q.L t).first_integral z hz)]
    exact ((q.L t).first_integral z hz).deriv.symm
  simp only [familyXi]
  exact h1.trans h2
theorem layerAx_Q0_p0 (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (q : DiplomPhysical.Pullback.FirstMatch.Fixed P φm φp p₀ Qm Qp) (t : ℝ) {z : ℝ}
    (hz : z ≤ 0) :
    derivWithin (fun y => P.Am y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
        (φm (P.x0 t) t + Q0cand P φm φp .minus z t (p₀ t))
        * familyXi (Iic 0) (Q0cand P φm φp .minus) z t (p₀ t)
      = DiplomPhysical.Pullback.FirstMatch.layerAx P.Am (Icc P.stateLo P.stateHi) P.x0 φm Qm z t := by
  rw [familyXi_Q0_p0 i q t hz]
  have h := (Q0cand_identify i q z t).1 hz
  simp only [DiplomPhysical.Pullback.FirstMatch.layerAx, h]
theorem pDeriv_Q0_jet_p0 (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (q : DiplomPhysical.Pullback.FirstMatch.Fixed P φm φp p₀ Qm Qp) (t : ℝ) {z : ℝ}
    (hz : z ≤ 0) :
    HasDerivWithinAt (fun w => familyP (Q0cand P φm φp .minus) w t (p₀ t))
      (DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm Qm z t
        * familyP (Q0cand P φm φp .minus) z t (p₀ t)) (Iic 0) z := by
  have hp₀ : p₀ t ∈ Ioo (φm (P.x0 t) t) (φp (P.x0 t) t) := i.tr.in_interval t
  have h := pDeriv_Q0_hasDerivWithin_minus i t hp₀ hz
  rw [layerCoef_Q0_p0 i q t hz] at h
  exact h
theorem layerCoef_jet_p0 (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (q : DiplomPhysical.Pullback.FirstMatch.Fixed P φm φp p₀ Qm Qp) (t : ℝ) {z : ℝ}
    (hz : z ≤ 0) :
    HasDerivWithinAt (fun w => DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm Qm w t)
      (DiplomPhysical.Pullback.FirstMatch.layerAx P.Am (Icc P.stateLo P.stateHi) P.x0 φm Qm z t)
      (Iic 0) z := by
  have hp₀ : p₀ t ∈ Ioo (φm (P.x0 t) t) (φp (P.x0 t) t) := i.tr.in_interval t
  have h := layerCoef_hasDerivWithin_minus i t hp₀ hz
  have hEq : ∀ w ∈ Iic (0 : ℝ), P.Am (φm (P.x0 t) t + Q0cand P φm φp .minus w t (p₀ t)) (P.x0 t) t 0
      = DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm Qm w t := fun w hw =>
    layerCoef_Q0_p0 i q t hw
  have h2 : HasDerivWithinAt (fun w => DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm Qm w t)
      (derivWithin (fun y => P.Am y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
        (φm (P.x0 t) t + Q0cand P φm φp .minus z t (p₀ t))
        * familyXi (Iic 0) (Q0cand P φm φp .minus) z t (p₀ t)) (Iic 0) z :=
    h.congr (fun w hw => (hEq w hw).symm) ((hEq z hz).symm)
  rwa [layerAx_Q0_p0 i q t hz] at h2
theorem pDeriv_Q0_decay_p0 (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧
      ∀ z ≤ 0, |familyP (Q0cand P φm φp .minus) z t (p₀ t)| ≤ C * Real.exp (-κ * |z|) := by
  have hc := famCoreM i t
  have hp₀ : p₀ t ∈ Ioo (φm (P.x0 t) t) (φp (P.x0 t) t) := i.tr.in_interval t
  have hφp := rangeP i t
  obtain ⟨M, hM, hMle⟩ := hc.ratio_upper
  obtain ⟨c, hcpos, hcle⟩ := hc.ratio_lower
  have hΦpos : 0 < Diplom.FF (sideCoeff P .minus t) (φm (P.x0 t) t) (p₀ t) :=
    hc.phi_pos ⟨hp₀.1, hp₀.2.le⟩
  refine ⟨M * (φp (P.x0 t) t - φm (P.x0 t) t)
      / Diplom.FF (sideCoeff P .minus t) (φm (P.x0 t) t) (p₀ t), c,
    div_pos (mul_pos hM (by linarith [i.h.interface_order t])) hΦpos, hcpos, ?_⟩
  intro z hz
  have hq : Q0cand P φm φp .minus z t (p₀ t) ∈ Ioc 0 (φp (P.x0 t) t - φm (P.x0 t) t) := by
    simpa only [Q0cand] using hc.famQ0_mem (p := p₀ t) hp₀ hz
  have htail : Q0cand P φm φp .minus z t (p₀ t)
      ≤ (φp (P.x0 t) t - φm (P.x0 t) t) * Real.exp (c * z) := by
    simpa only [Q0cand] using hc.famQ0_tail_zero hcpos hcle hp₀ hz
  have hquot := familyP_minus_eq i t hp₀ z hz
  have hu_mem : φm (P.x0 t) t + Q0cand P φm φp .minus z t (p₀ t)
      ∈ Ioc (φm (P.x0 t) t) (φp (P.x0 t) t) :=
    ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hnumpos : 0 < Diplom.FF (sideCoeff P .minus t) (φm (P.x0 t) t)
      (φm (P.x0 t) t + Q0cand P φm φp .minus z t (p₀ t)) := hc.phi_pos hu_mem
  have hupper : Diplom.FF (sideCoeff P .minus t) (φm (P.x0 t) t)
      (φm (P.x0 t) t + Q0cand P φm φp .minus z t (p₀ t))
      ≤ M * Q0cand P φm φp .minus z t (p₀ t) := by
    have := hMle _ hu_mem
    simpa only [show φm (P.x0 t) t + Q0cand P φm φp .minus z t (p₀ t) - φm (P.x0 t) t
      = Q0cand P φm φp .minus z t (p₀ t) by ring] using this
  have hnonneg : 0 ≤ familyP (Q0cand P φm φp .minus) z t (p₀ t) := by
    rw [hquot]
    exact div_nonneg hnumpos.le hΦpos.le
  rw [abs_of_nonneg hnonneg, hquot]
  rw [div_le_iff₀ hΦpos]
  have hexp : Real.exp (-c * |z|) = Real.exp (c * z) := by
    rw [abs_of_nonpos hz]
    ring_nf
  rw [hexp]
  have hR : M * (φp (P.x0 t) t - φm (P.x0 t) t)
        / Diplom.FF (sideCoeff P .minus t) (φm (P.x0 t) t) (p₀ t) * Real.exp (c * z)
        * Diplom.FF (sideCoeff P .minus t) (φm (P.x0 t) t) (p₀ t)
      = M * (φp (P.x0 t) t - φm (P.x0 t) t) * Real.exp (c * z) := by
    field_simp
  rw [hR]
  calc Diplom.FF (sideCoeff P .minus t) (φm (P.x0 t) t)
        (φm (P.x0 t) t + Q0cand P φm φp .minus z t (p₀ t))
      ≤ M * Q0cand P φm φp .minus z t (p₀ t) := hupper
    _ ≤ M * ((φp (P.x0 t) t - φm (P.x0 t) t) * Real.exp (c * z)) :=
        mul_le_mul_of_nonneg_left htail hM.le
    _ = M * (φp (P.x0 t) t - φm (P.x0 t) t) * Real.exp (c * z) := by ring
theorem tendsto_zero_of_abs_exp_bound {F : ℝ → ℝ} {C κ : ℝ} (hκ : 0 < κ)
    (h : ∀ z ≤ 0, |F z| ≤ C * Real.exp (-κ * |z|)) : Tendsto F atBot (𝓝 0) := by
  have hcξ : Tendsto (fun z : ℝ => κ * z) atBot atBot :=
    (Filter.tendsto_const_mul_atBot_of_pos hκ).2 Filter.tendsto_id
  have hexp : Tendsto (fun z : ℝ => Real.exp (κ * z)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hcξ
  have hup : Tendsto (fun z : ℝ => C * Real.exp (κ * z)) atBot (𝓝 0) := by
    simpa using hexp.const_mul C
  have hdown : Tendsto (fun z : ℝ => -(C * Real.exp (κ * z))) atBot (𝓝 0) := by
    simpa using hup.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (f := F)
    (g := fun z : ℝ => -(C * Real.exp (κ * z))) (h := fun z : ℝ => C * Real.exp (κ * z))
    hdown hup ?_ ?_
  · filter_upwards [eventually_le_atBot (0 : ℝ)] with z hz
    have h' := h z hz
    rw [abs_of_nonpos hz] at h'
    have he : -κ * -z = κ * z := by ring
    rw [he] at h'
    have := neg_abs_le (F z)
    linarith [h', this]
  · filter_upwards [eventually_le_atBot (0 : ℝ)] with z hz
    have h' := h z hz
    rw [abs_of_nonpos hz] at h'
    have he : -κ * -z = κ * z := by ring
    rw [he] at h'
    linarith [h', le_abs_self (F z)]
theorem layerA_bound (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (q : DiplomPhysical.Pullback.FirstMatch.Fixed P φm φp p₀ Qm Qp) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t z, z ≤ 0 →
      |DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm Qm z t| ≤ A := by
  obtain ⟨A, hA, hbound⟩ := (DiplomPhysical.Pullback.FirstMatch.left_facts i.toInputs q).bound
  exact ⟨A, hA, fun t z hz => hbound t z hz⟩
theorem Q1_bridge_of_solves_minus (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (q : DiplomPhysical.Pullback.FirstMatch.Fixed P φm φp p₀ Qm Qp) (t : ℝ)
    {Q1 V1 : ℝ → ℝ}
    (hQ1 : ∀ z ≤ 0, HasDerivWithinAt Q1 (V1 z) (Iic 0) z)
    (hV1 : ∀ z ≤ 0, HasDerivWithinAt V1
      (DiplomPhysical.Pullback.FirstMatch.layerAx P.Am (Icc P.stateLo P.stateHi) P.x0 φm Qm z t * Q1 z
        + DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm Qm z t * V1 z
        + DiplomPhysical.Pullback.FirstMatch.Hm P E φm Qm z t) (Iic 0) z)
    (h0 : Q1 0 = - regular1 P φm φp E .minus (P.x0 t) t)
    (lQ1 : Tendsto Q1 atBot (𝓝 0)) (lV1 : Tendsto V1 atBot (𝓝 0)) :
    ∀ z ≤ 0, Q1 z = fixedLayer1 P φm φp Qm Qp E .minus z t
      - p1 P φm φp Qm Qp E t * familyP (Q0cand P φm φp .minus) z t (p₀ t) := by
  obtain ⟨A, hA, hcap⟩ := layerA_bound i q
  have hm := DiplomPhysical.Pullback.FirstMatch.physical_first_order_of_fixed i.toInputs q
  dsimp only at hm
  obtain ⟨Cdec, hCdec, kdec, hkdec, hdec⟩ := hm.decay
  obtain ⟨Cy, κy, hCy, hκy, hydec⟩ := pDeriv_Q0_decay_p0 i t
  have hp₀ : p₀ t ∈ Ioo (φm (P.x0 t) t) (φp (P.x0 t) t) := i.tr.in_interval t
  set y : ℝ → ℝ := fun z => familyP (Q0cand P φm φp .minus) z t (p₀ t) with hydef
  set Ym : ℝ → ℝ := fun z => DiplomPhysical.Pullback.HalfLineResponse.leftY
    (DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm Qm)
    (DiplomPhysical.Pullback.FirstMatch.Hm P E φm Qm)
    (DiplomPhysical.Pullback.ProtoR12.dMinus P φm φp Qm Qp E) z t with hYmdef
  set Vm : ℝ → ℝ := fun z => DiplomPhysical.Pullback.HalfLineResponse.leftV
    (DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm Qm)
    (DiplomPhysical.Pullback.FirstMatch.Hm P E φm Qm)
    (DiplomPhysical.Pullback.ProtoR12.dMinus P φm φp Qm Qp E) z t with hVmdef
  set W : ℝ → ℝ := fun z => Ym z - p1 P φm φp Qm Qp E t * y z with hWdef
  set W' : ℝ → ℝ := fun z => Vm z - p1 P φm φp Qm Qp E t
    * (DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm Qm z t * y z) with hW'def

  have hYm_eq : ∀ z, Ym z = fixedLayer1 P φm φp Qm Qp E .minus z t := by
    intro z
    simp only [hYmdef, fixedLayer1, DiplomPhysical.Pullback.ProtoR23.QlayM]

  have hy : ∀ z ≤ 0, HasDerivWithinAt (fun w => familyP (Q0cand P φm φp .minus) w t (p₀ t))
      (DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm Qm z t
        * familyP (Q0cand P φm φp .minus) z t (p₀ t)) (Iic 0) z :=
    fun z hz => pDeriv_Q0_jet_p0 i q t hz

  have hW : ∀ z ≤ 0, HasDerivWithinAt W (W' z) (Iic 0) z := by
    intro z hz
    have h1 : HasDerivWithinAt (fun w => Ym w) (Vm z) (Iic 0) z := (hm.minus.spatial t z hz).1
    have h2 : HasDerivWithinAt (fun w => p1 P φm φp Qm Qp E t * y w)
        (p1 P φm φp Qm Qp E t * (DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm Qm z t * y z))
        (Iic 0) z := (hy z hz).const_mul _
    exact h1.sub h2
  have hW' : ∀ z ≤ 0, HasDerivWithinAt W'
      (DiplomPhysical.Pullback.FirstMatch.layerAx P.Am (Icc P.stateLo P.stateHi) P.x0 φm Qm z t * W z
        + DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm Qm z t * W' z
        + DiplomPhysical.Pullback.FirstMatch.Hm P E φm Qm z t) (Iic 0) z := by
    intro z hz
    have h1 : HasDerivWithinAt (fun w => Vm w)
        (DiplomPhysical.Pullback.FirstMatch.layerAx P.Am (Icc P.stateLo P.stateHi) P.x0 φm Qm z t * Ym z
          + DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm Qm z t * Vm z
          + DiplomPhysical.Pullback.FirstMatch.Hm P E φm Qm z t) (Iic 0) z := (hm.minus.spatial t z hz).2
    have h2 : HasDerivWithinAt
        (fun w => DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm Qm w t * y w)
        (DiplomPhysical.Pullback.FirstMatch.layerAx P.Am (Icc P.stateLo P.stateHi) P.x0 φm Qm z t * y z
          + DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm Qm z t
            * (DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm Qm z t * y z)) (Iic 0) z :=
      (layerCoef_jet_p0 i q t hz).mul (hy z hz)
    have h3 : HasDerivWithinAt
        (fun w => p1 P φm φp Qm Qp E t * (DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm Qm w t * y w))
        (p1 P φm φp Qm Qp E t
          * (DiplomPhysical.Pullback.FirstMatch.layerAx P.Am (Icc P.stateLo P.stateHi) P.x0 φm Qm z t * y z
            + DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm Qm z t
              * (DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm Qm z t * y z))) (Iic 0) z :=
      h2.const_mul _
    have hmain := h1.sub h3
    have hfun : W' = fun w => Vm w - p1 P φm φp Qm Qp E t
        * (DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm Qm w t * y w) := rfl
    have hval : (DiplomPhysical.Pullback.FirstMatch.layerAx P.Am (Icc P.stateLo P.stateHi) P.x0 φm Qm z t * Ym z
          + DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm Qm z t * Vm z
          + DiplomPhysical.Pullback.FirstMatch.Hm P E φm Qm z t)
        - p1 P φm φp Qm Qp E t
          * (DiplomPhysical.Pullback.FirstMatch.layerAx P.Am (Icc P.stateLo P.stateHi) P.x0 φm Qm z t * y z
            + DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm Qm z t
              * (DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm Qm z t * y z))
        = DiplomPhysical.Pullback.FirstMatch.layerAx P.Am (Icc P.stateLo P.stateHi) P.x0 φm Qm z t * W z
          + DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm Qm z t * W' z
          + DiplomPhysical.Pullback.FirstMatch.Hm P E φm Qm z t := by
      simp only [hWdef, hfun]
      ring
    rw [hfun, ← hval]
    exact hmain

  have lW : Tendsto W atBot (𝓝 0) := by
    refine tendsto_zero_of_abs_exp_bound (C := Cdec + |p1 P φm φp Qm Qp E t| * Cy)
      (κ := min kdec κy) (lt_min hkdec hκy) ?_
    intro z hz
    have h1s : |Ym z| + |Vm z| ≤ Cdec * Real.exp (-kdec * |z|) := (hdec t z).1 hz
    have h2 := hydec z hz
    have hyabs : |y z| ≤ Cy * Real.exp (-κy * |z|) := by
      simpa only [hydef] using h2
    have hyYm : |y z| = |familyP (Q0cand P φm φp .minus) z t (p₀ t)| := rfl
    rw [hWdef]
    have hsplit : |Ym z - p1 P φm φp Qm Qp E t * y z|
        ≤ |Ym z| + |p1 P φm φp Qm Qp E t| * |y z| := by
      calc |Ym z - p1 P φm φp Qm Qp E t * y z|
          = |Ym z + -(p1 P φm φp Qm Qp E t * y z)| := by ring_nf
        _ ≤ |Ym z| + |-(p1 P φm φp Qm Qp E t * y z)| := abs_add_le _ _
        _ = |Ym z| + |p1 P φm φp Qm Qp E t| * |y z| := by
            rw [abs_neg, abs_mul]
    have hkmin : ∀ (a b : ℝ), 0 < a → 0 < b →
        Real.exp (-a * |z|) ≤ Real.exp (-(min a b) * |z|) := by
      intro a b ha hb
      apply Real.exp_le_exp.mpr
      have hle : min a b ≤ a := min_le_left _ _
      have hzabs : 0 ≤ |z| := abs_nonneg z
      nlinarith
    have hkmin' : ∀ (a b : ℝ), 0 < a → 0 < b →
        Real.exp (-b * |z|) ≤ Real.exp (-(min a b) * |z|) := by
      intro a b ha hb
      apply Real.exp_le_exp.mpr
      have hle : min a b ≤ b := min_le_right _ _
      have hzabs : 0 ≤ |z| := abs_nonneg z
      nlinarith
    have e1 : |Ym z| ≤ Cdec * Real.exp (-(min kdec κy) * |z|) := by
      have h2 : |Ym z| ≤ Cdec * Real.exp (-kdec * |z|) := by
        linarith [h1s, abs_nonneg (Vm z)]
      exact h2.trans (mul_le_mul_of_nonneg_left (hkmin kdec κy hkdec hκy) hCdec.le)
    have e2 : |p1 P φm φp Qm Qp E t| * |y z|
        ≤ |p1 P φm φp Qm Qp E t| * Cy * Real.exp (-(min kdec κy) * |z|) := by
      have h3 : |y z| ≤ Cy * Real.exp (-(min kdec κy) * |z|) := by
        refine hyabs.trans ?_
        exact mul_le_mul_of_nonneg_left (hkmin' kdec κy hkdec hκy) hCy.le
      calc |p1 P φm φp Qm Qp E t| * |y z|
          ≤ |p1 P φm φp Qm Qp E t| * (Cy * Real.exp (-(min kdec κy) * |z|)) :=
            mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
        _ = |p1 P φm φp Qm Qp E t| * Cy * Real.exp (-(min kdec κy) * |z|) := by ring
    calc |Ym z - p1 P φm φp Qm Qp E t * y z| ≤ |Ym z| + |p1 P φm φp Qm Qp E t| * |y z| := hsplit
      _ ≤ Cdec * Real.exp (-(min kdec κy) * |z|)
            + |p1 P φm φp Qm Qp E t| * Cy * Real.exp (-(min kdec κy) * |z|) := add_le_add e1 e2
      _ = (Cdec + |p1 P φm φp Qm Qp E t| * Cy) * Real.exp (-(min kdec κy) * |z|) := by ring
  have lW' : Tendsto W' atBot (𝓝 0) := by
    refine tendsto_zero_of_abs_exp_bound (C := Cdec + |p1 P φm φp Qm Qp E t| * (A * Cy))
      (κ := min kdec κy) (lt_min hkdec hκy) ?_
    intro z hz
    have h1s : |Ym z| + |Vm z| ≤ Cdec * Real.exp (-kdec * |z|) := (hdec t z).1 hz
    have h2 := hydec z hz
    rw [hW'def]
    have hsplit : |Vm z - p1 P φm φp Qm Qp E t
        * (DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm Qm z t * y z)|
        ≤ |Vm z| + |p1 P φm φp Qm Qp E t| * (A * |y z|) := by
      calc |Vm z - p1 P φm φp Qm Qp E t
            * (DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm Qm z t * y z)|
          = |Vm z + -(p1 P φm φp Qm Qp E t
              * (DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm Qm z t * y z))| := by ring_nf
        _ ≤ |Vm z| + |-(p1 P φm φp Qm Qp E t
              * (DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm Qm z t * y z))| := abs_add_le _ _
        _ = |Vm z| + |p1 P φm φp Qm Qp E t * (DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm Qm z t * y z)| := by
            rw [abs_neg]
        _ ≤ |Vm z| + |p1 P φm φp Qm Qp E t| * (A * |y z|) := by
            have h3 : |DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm Qm z t * y z|
                ≤ A * |y z| := by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (hcap t z hz) (abs_nonneg _)
            have := abs_mul (p1 P φm φp Qm Qp E t)
              (DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm Qm z t * y z)
            calc |Vm z| + |p1 P φm φp Qm Qp E t
                  * (DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm Qm z t * y z)|
                = |Vm z| + |p1 P φm φp Qm Qp E t|
                  * |DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm Qm z t * y z| := by rw [this]
              _ ≤ |Vm z| + |p1 P φm φp Qm Qp E t| * (A * |y z|) := by gcongr
    have hkmin : Real.exp (-κy * |z|) ≤ Real.exp (-(min kdec κy) * |z|) := by
      apply Real.exp_le_exp.mpr
      have hle : min kdec κy ≤ κy := min_le_right _ _
      have hzabs : 0 ≤ |z| := abs_nonneg z
      nlinarith
    have hkminm : Real.exp (-kdec * |z|) ≤ Real.exp (-(min kdec κy) * |z|) := by
      apply Real.exp_le_exp.mpr
      have hle : min kdec κy ≤ kdec := min_le_left _ _
      have hzabs : 0 ≤ |z| := abs_nonneg z
      nlinarith
    have e1 : |Vm z| ≤ Cdec * Real.exp (-(min kdec κy) * |z|) := by
      have h2 : |Vm z| ≤ Cdec * Real.exp (-kdec * |z|) := by
        linarith [h1s, abs_nonneg (Ym z)]
      exact h2.trans (mul_le_mul_of_nonneg_left hkminm hCdec.le)
    have e2 : |p1 P φm φp Qm Qp E t| * (A * |y z|)
        ≤ |p1 P φm φp Qm Qp E t| * (A * Cy) * Real.exp (-(min kdec κy) * |z|) := by
      have h3 : A * |y z| ≤ A * (Cy * Real.exp (-(min kdec κy) * |z|)) := by
        refine mul_le_mul_of_nonneg_left ?_ hA
        refine (h2.trans ?_)
        exact mul_le_mul_of_nonneg_left hkmin hCy.le
      calc |p1 P φm φp Qm Qp E t| * (A * |y z|)
          ≤ |p1 P φm φp Qm Qp E t| * (A * (Cy * Real.exp (-(min kdec κy) * |z|))) :=
            mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
        _ = |p1 P φm φp Qm Qp E t| * (A * Cy) * Real.exp (-(min kdec κy) * |z|) := by ring
    calc |Vm z - p1 P φm φp Qm Qp E t
          * (DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm Qm z t * y z)|
        ≤ |Vm z| + |p1 P φm φp Qm Qp E t| * (A * |y z|) := hsplit
      _ ≤ Cdec * Real.exp (-(min kdec κy) * |z|)
            + |p1 P φm φp Qm Qp E t| * (A * Cy) * Real.exp (-(min kdec κy) * |z|) := add_le_add e1 e2
      _ = (Cdec + |p1 P φm φp Qm Qp E t| * (A * Cy))
            * Real.exp (-(min kdec κy) * |z|) := by ring

  have hΦpos : 0 < Diplom.FF (sideCoeff P .minus t) (φm (P.x0 t) t) (p₀ t) :=
    (famCoreM i t).phi_pos ⟨hp₀.1, hp₀.2.le⟩
  have hy0 : y 0 = 1 := by
    have h := familyP_minus_eq i t hp₀ 0 (le_refl (0 : ℝ))
    simp only [hydef]
    rw [h]
    have hb : Q0cand P φm φp .minus 0 t (p₀ t) = p₀ t - φm (P.x0 t) t :=
      Q0cand_boundary i .minus t (p₀ t) hp₀.1 hp₀.2
    rw [hb, show φm (P.x0 t) t + (p₀ t - φm (P.x0 t) t) = p₀ t by ring]
    exact div_self (ne_of_gt hΦpos)
  have hWm0 : W 0 = Q1 0 := by
    simp only [hWdef]
    rw [show Ym 0 = fixedLayer1 P φm φp Qm Qp E .minus 0 t from hYm_eq 0,
      fixedLayer1_zero_minus i q t, hy0, mul_one]
    linarith [h0]

  have hsubfun : (fun x : ℝ => Q1 x - W x) = (Q1 - W) := by
    funext x
    rfl
  have hsubfun' : (fun x : ℝ => V1 x - W' x) = (V1 - W') := by
    funext x
    rfl
  have hZ : ∀ z ≤ 0, HasDerivWithinAt (Q1 - W) (V1 z - W' z) (Iic 0) z := by
    intro z hz
    exact (hQ1 z hz).sub (hW z hz)
  have hZ' : ∀ z ≤ 0, HasDerivWithinAt (V1 - W')
      (DiplomPhysical.Pullback.FirstMatch.layerAx P.Am (Icc P.stateLo P.stateHi) P.x0 φm Qm z t
          * (Q1 - W) z
        + DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm Qm z t * (V1 - W') z) (Iic 0) z := by
    intro z hz
    have h := (hV1 z hz).sub (hW' z hz)
    have hval : (DiplomPhysical.Pullback.FirstMatch.layerAx P.Am (Icc P.stateLo P.stateHi) P.x0 φm Qm z t * Q1 z
          + DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm Qm z t * V1 z
          + DiplomPhysical.Pullback.FirstMatch.Hm P E φm Qm z t)
        - (DiplomPhysical.Pullback.FirstMatch.layerAx P.Am (Icc P.stateLo P.stateHi) P.x0 φm Qm z t * W z
          + DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm Qm z t * W' z
          + DiplomPhysical.Pullback.FirstMatch.Hm P E φm Qm z t)
        = DiplomPhysical.Pullback.FirstMatch.layerAx P.Am (Icc P.stateLo P.stateHi) P.x0 φm Qm z t
            * (Q1 - W) z
          + DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm Qm z t * (V1 - W') z := by
      simp only [Pi.sub_apply]
      ring
    rw [hval] at h
    exact h
  have lZ : Tendsto (Q1 - W) atBot (𝓝 0) := by
    have h := lQ1.sub lW
    rw [sub_zero, hsubfun] at h
    exact h
  have lZ' : Tendsto (V1 - W') atBot (𝓝 0) := by
    have h := lV1.sub lW'
    rw [sub_zero, hsubfun'] at h
    exact h
  have hZ0 : (Q1 - W) 0 = 0 := by
    simp only [Pi.sub_apply]
    rw [hWm0]
    ring
  have key := left_homogeneous_zero_of_decay
    (a := fun z => DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm Qm z t)
    (ax := fun z => DiplomPhysical.Pullback.FirstMatch.layerAx P.Am (Icc P.stateLo P.stateHi) P.x0 φm Qm z t)
    (Y := Q1 - W) (V := V1 - W') (A := A)
    (fun z hz => hcap t z hz) (fun z hz => layerCoef_jet_p0 i q t hz) hZ hZ' hZ0 lZ lZ'
  intro z hz
  have hzero : (Q1 - W) z = 0 := (key z hz).1
  rw [Pi.sub_apply] at hzero
  have hWz : W z = Ym z - p1 P φm φp Qm Qp E t * y z := by simp only [hWdef]
  rw [hWz, hYm_eq z] at hzero
  linarith
end Rev128SecondOrderBarrier
