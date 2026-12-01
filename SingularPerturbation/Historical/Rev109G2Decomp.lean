import SingularPerturbation.FirstOrder.Rev107UxixiExpand

set_option linter.unusedVariables false
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
open Diplom DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstMatch DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.ThirdCoefficients DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.InterfaceJets DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.FiniteInterval DiplomPhysical.Pullback.FiniteLayerTime
open ParameterDerivativeContract DiplomPhysical.Pullback.ProtoR4Fix
open DiplomPhysical.Pullback.ProtoR12 DiplomPhysical.Pullback.ProtoR26
open DiplomPhysical.Pullback.ProtoR23
namespace DiplomPhysical.Pullback.ProbeRev109
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
set_option maxHeartbeats 16000000 in
theorem Q1_second (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    deriv (fun z => deriv (fun w => QlayP P φm φp Qm Qp E 1 w t) z) ξ
      = DiplomPhysical.Pullback.Rev95G2Residual.A0 P φp Qp t ξ
          * deriv (fun z => QlayP P φm φp Qm Qp E 1 z t) ξ
        + derivWithin (fun z => P.Ap z (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
            (φp (P.x0 t) t + Qp ξ t) * deriv (fun z => Qp z t) ξ
            * QlayP P φm φp Qm Qp E 1 ξ t
        + Hp P E φp Qp ξ t := by
  let Y : ℝ → ℝ := fun z => QlayP P φm φp Qm Qp E 1 z t
  let V : ℝ → ℝ := fun z => DiplomPhysical.Pullback.HalfLineResponse.outwardV (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E) z t
  have hYV : ∀ z : ℝ, 0 < z → deriv Y z = V z := by
    intro z hz
    have hsp := ((physical_first_order_of_fixed (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (Qm := Qm) (Qp := Qp) (E := E) i q).plus.spatial t z hz.le).1
    have hdw := hsp.derivWithin ((uniqueDiffWithinAt_Ici z).mono (fun y hy => le_trans hz.le hy))
    have hnh : Ici (0 : ℝ) ∈ 𝓝 z := Ici_mem_nhds hz
    have hfun : Y = fun w => DiplomPhysical.Pullback.HalfLineResponse.outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E) w t := by
      funext w; dsimp only [Y]; rfl
    rw [hfun, ← derivWithin_of_mem_nhds hnh]
    exact hdw
  have hVderiv : HasDerivAt V (layerAx P.Ap (Icc P.stateLo P.stateHi) P.x0 φp Qp ξ t * Y ξ
      + layerA P.Ap P.x0 φp Qp ξ t * V ξ + Hp P E φp Qp ξ t) ξ := by
    have hsp := ((physical_first_order_of_fixed (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (Qm := Qm) (Qp := Qp) (E := E) i q).plus.spatial t ξ hξ.le).2
    have hdw := hsp.hasDerivAt (Ici_mem_nhds hξ)
    change HasDerivAt (fun w => DiplomPhysical.Pullback.HalfLineResponse.outwardV (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (fun t => physicalLevel P E φm φp Qm Qp t - DiplomPhysical.Pullback.FirstMatch.Vp P E φp t) w t)
      (layerAx P.Ap (Icc P.stateLo P.stateHi) P.x0 φp Qp ξ t
        * DiplomPhysical.Pullback.HalfLineResponse.outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (fun t => physicalLevel P E φm φp Qm Qp t - DiplomPhysical.Pullback.FirstMatch.Vp P E φp t) ξ t
        + layerA P.Ap P.x0 φp Qp ξ t
        * DiplomPhysical.Pullback.HalfLineResponse.outwardV (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (fun t => physicalLevel P E φm φp Qm Qp t - DiplomPhysical.Pullback.FirstMatch.Vp P E φp t) ξ t
        + Hp P E φp Qp ξ t) ξ
    exact hdw
  have hYeq : (fun z => deriv Y z) =ᶠ[𝓝 ξ] V := by
    filter_upwards [Ioi_mem_nhds hξ] with z hz
    exact hYV z hz
  have hderivY : deriv (fun z => deriv Y z) ξ = deriv V ξ := hYeq.deriv_eq
  have hVval : deriv V ξ = layerAx P.Ap (Icc P.stateLo P.stateHi) P.x0 φp Qp ξ t * Y ξ
      + layerA P.Ap P.x0 φp Qp ξ t * V ξ + Hp P E φp Qp ξ t := hVderiv.deriv
  have hfun : (fun z => deriv (fun w => QlayP P φm φp Qm Qp E 1 w t) z) = (fun z => deriv Y z) := by
    funext z; rfl
  rw [hfun, hderivY, hVval]
  have hVxi : V ξ = deriv Y ξ := (hYV ξ hξ).symm
  rw [hVxi]
  simp only [Y, layerAx, layerA, DiplomPhysical.Pullback.Rev95G2Residual.A0]
  ring
theorem Hp_eq (i : Inputs P φm φp p₀ E)
    (t ξ : ℝ) :
    Hp P E φp Qp ξ t
      = (derivWithin (fun z => P.Ap z (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
            (φp (P.x0 t) t + Qp ξ t)
          * (ξ * DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t
              + regP P φp E (P.x0 t) t)
          + ξ * derivWithin (fun z => P.Ap (φp (P.x0 t) t + Qp ξ t) z t 0)
              (Icc (P.x0 t) 1) (P.x0 t)
          + derivWithin (fun e => P.Ap (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t e) (Icc 0 E) 0
          - deriv P.x0 t)
        * deriv (fun z => Qp z t) ξ
        + P.Ap (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t 0
          * DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t
        + P.fp (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t 0 := by
  have hn : P.Ap (φp (P.x0 t) t) (P.x0 t) t 0 ≠ 0 :=
    (i.h.sign_p (P.x0 t, t) ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩).ne
  have h := DiplomPhysical.Pullback.LayerSourceJet.sideSource_eq (A := P.Ap) (f := P.fp)
    (S := Icc (P.x0 t) 1) (Y := Icc P.stateLo P.stateHi) (E := E)
    (e := φp (P.x0 t) t) (x := P.x0 t) (t := t) (ξ := ξ)
    (v := regP P φp E (P.x0 t) t) (speed := deriv P.x0 t) (q := Qp ξ t)
    (Φ := deriv (fun z => Qp z t) ξ) hn
  simpa only [Hp, DiplomPhysical.Pullback.WeightedSource.profileSource,
    DiplomPhysical.Pullback.LayerSourceJet.slope, regP] using h
theorem a1_eq (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (t ξ : ℝ) :
    DiplomPhysical.Pullback.Rev93.a1 P φm φp Qm Qp E t ξ
      = derivWithin (fun z => P.Ap z (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
            (φp (P.x0 t) t + Qp ξ t)
          * (ξ * DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t
              + regP P φp E (P.x0 t) t + QlayP P φm φp Qm Qp E 1 ξ t)
        + derivWithin (fun z => P.Ap (φp (P.x0 t) t + Qp ξ t) z t 0)
            (Icc (P.x0 t) 1) (P.x0 t) * ξ
        + derivWithin (fun e => P.Ap (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t e) (Icc 0 E) 0 := by
  unfold DiplomPhysical.Pullback.Rev93.a1 DiplomPhysical.Pullback.Rev93.au
    DiplomPhysical.Pullback.Rev93.ax DiplomPhysical.Pullback.Rev93.ae
    DiplomPhysical.Pullback.Rev89.v1
  ring
end DiplomPhysical.Pullback.ProbeRev109
