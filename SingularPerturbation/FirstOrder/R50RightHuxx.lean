import SingularPerturbation.FirstOrder.R49RegPiece

open Set Filter MeasureTheory
open Diplom
open scoped Topology intervalIntegral ContDiff
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.MatchingIntegral
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.ThirdCoefficients
open DiplomPhysical.Pullback.JointCThree
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.InterfaceJets
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.HalfLineResponse
open DiplomPhysical.FiniteInterval
open ParameterDerivativeContract
open DiplomPhysical.Pullback.ProtoR7
open DiplomPhysical.Pullback.ProtoR7Phys
open DiplomPhysical.Pullback.ProtoR11
open DiplomPhysical.Pullback.ProtoR12
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR26
open DiplomPhysical.Pullback.ProtoR30
open DiplomPhysical.Pullback.ProtoR31
open DiplomPhysical.Pullback.ProtoR33
open DiplomPhysical.Pullback.ProtoR34
open DiplomPhysical.Pullback.ProtoR35
open DiplomPhysical.Pullback.ProtoR37
open DiplomPhysical.Pullback.ProtoR38
open DiplomPhysical.Pullback.ProtoR39
open DiplomPhysical.Pullback.ProtoR40
open DiplomPhysical.Pullback.ProtoR41
open DiplomPhysical.Pullback.ProtoR42
open DiplomPhysical.Pullback.ProtoR43
open DiplomPhysical.Pullback.ProtoR44
open DiplomPhysical.Pullback.ProtoR45
open DiplomPhysical.Pullback.ProtoR46
open DiplomPhysical.Pullback.ProtoR47
open DiplomPhysical.Pullback.ProtoR48
open DiplomPhysical.Pullback.ProtoR49
namespace DiplomPhysical.Pullback.ProtoR50
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
set_option maxHeartbeats 16000000 in
theorem Ux_right_eqOn (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : x ∈ Ioo (P.x0 t) 1) :
    (fun y => Ux (fun x t ε => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
        (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) ε y t)
      =ᶠ[𝓝 x] (fun y => (-(P.fp (φp y t) y t 0 / P.Ap (φp y t) y t 0)
        + (1 / ε) * deriv (fun ξ => Qp ξ t) ((y - P.x0 t) / ε)
        + ε * ((RegularData.source P.Ap P.fp
                (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
                (Function.uncurry φp) (y, t)
              - RegularData.weightW P.Ap P.fp
                  (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
                  (Function.uncurry φp) (y, t) * regP P φp E y t)
              / RegularData.weightA P.Ap (Function.uncurry φp) (y, t))
        + outwardV (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E)
            ((y - P.x0 t) / ε) t)) := by
  filter_upwards [Ioi_mem_nhds hx.1, Iio_mem_nhds hx.2] with y hy1 hy2
  exact (Un2_hasDerivAt_x_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q hε ⟨hy1, hy2⟩).deriv
set_option maxHeartbeats 16000000 in
theorem outwardV_second_diff (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : x ∈ Ioo (P.x0 t) 1) :
    DifferentiableAt ℝ (fun y => outwardV (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp)
      (dPlus P φm φp Qm Qp E) ((y - P.x0 t) / ε) t) x := by
  have hξ : 0 < (x - P.x0 t) / ε := div_pos (by linarith [hx.1]) hε
  have hsp := ((physical_first_order_of_fixed (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q).plus.spatial t ((x - P.x0 t) / ε) hξ.le).2
  have hd : HasDerivAt (fun ξ => outwardV (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp)
      (dPlus P φm φp Qm Qp E) ξ t)
      (layerAx P.Ap (Icc P.stateLo P.stateHi) P.x0 φp Qp ((x - P.x0 t) / ε) t
          * outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E)
              ((x - P.x0 t) / ε) t
        + layerA P.Ap P.x0 φp Qp ((x - P.x0 t) / ε) t
          * outwardV (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E)
              ((x - P.x0 t) / ε) t
        + Hp P E φp Qp ((x - P.x0 t) / ε) t) ((x - P.x0 t) / ε) :=
    hsp.hasDerivAt (Ici_mem_nhds hξ)
  have hinner : DifferentiableAt ℝ (fun y : ℝ => (y - P.x0 t) / ε) x :=
    ((differentiableAt_id.sub_const (P.x0 t)).div_const ε)
  have hcomp : DifferentiableAt ℝ ((fun ξ => outwardV (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp)
      (dPlus P φm φp Qm Qp E) ξ t) ∘ fun y : ℝ => (y - P.x0 t) / ε) x :=
    hd.differentiableAt.comp x hinner
  simpa only [Function.comp_def] using hcomp
set_option maxHeartbeats 16000000 in
theorem hUxx_right_of_pieces (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : x ∈ Ioo (P.x0 t) 1)
    (hφ : DifferentiableAt ℝ (fun y => -(P.fp (φp y t) y t 0 / P.Ap (φp y t) y t 0)) x)
    (hQ0 : DifferentiableAt ℝ (fun y => deriv (fun ξ => Qp ξ t) ((y - P.x0 t) / ε)) x)
    (hreg : DifferentiableAt ℝ (fun y =>
      (RegularData.source P.Ap P.fp
            (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
            (Function.uncurry φp) (y, t)
          - RegularData.weightW P.Ap P.fp
              (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
              (Function.uncurry φp) (y, t) * regP P φp E y t)
          / RegularData.weightA P.Ap (Function.uncurry φp) (y, t)) x) :
    HasDerivAt (fun y => Ux (fun x t ε => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
        (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) ε y t)
      (deriv (fun y => Ux (fun x t ε => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
        (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) ε y t) x) x := by
  have hV := outwardV_second_diff (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q hε hx
  have hsum : DifferentiableAt ℝ (fun y =>
      (-(P.fp (φp y t) y t 0 / P.Ap (φp y t) y t 0)
        + (1 / ε) * deriv (fun ξ => Qp ξ t) ((y - P.x0 t) / ε)
        + ε * ((RegularData.source P.Ap P.fp
                (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
                (Function.uncurry φp) (y, t)
              - RegularData.weightW P.Ap P.fp
                  (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
                  (Function.uncurry φp) (y, t) * regP P φp E y t)
              / RegularData.weightA P.Ap (Function.uncurry φp) (y, t))
        + outwardV (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E)
            ((y - P.x0 t) / ε) t)) x :=
    ((hφ.add (hQ0.const_mul (1 / ε))).add (hreg.const_mul ε)).add hV
  exact (hsum.congr_of_eventuallyEq
    (Ux_right_eqOn (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
      (E := E) i q hε hx)).hasDerivAt
set_option maxHeartbeats 16000000 in
theorem Res_sub_right'' (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : x ∈ Ioo (P.x0 t) 1)
    (hφ : DifferentiableAt ℝ (fun y => -(P.fp (φp y t) y t 0 / P.Ap (φp y t) y t 0)) x)
    (hQ0 : DifferentiableAt ℝ (fun y => deriv (fun ξ => Qp ξ t) ((y - P.x0 t) / ε)) x)
    (hreg : DifferentiableAt ℝ (fun y =>
      (RegularData.source P.Ap P.fp
            (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
            (Function.uncurry φp) (y, t)
          - RegularData.weightW P.Ap P.fp
              (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
              (Function.uncurry φp) (y, t) * regP P φp E y t)
          / RegularData.weightA P.Ap (Function.uncurry φp) (y, t)) x)
    {ut : ℝ}
    (hUt : HasDerivAt (fun s => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
        (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε x s) ut t) :
    ResidualSide (fun u x t ε => P.Ap u x t ε) (fun u x t ε => P.fp u x t ε)
        (fun x t ε => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
          + corrTerm P φm φp Qm Qp E ε x t) ε x t
      - ResidualSide (fun u x t ε => P.Ap u x t ε) (fun u x t ε => P.fp u x t ε)
        (fun x t ε => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) ε x t
      = ε * (corrTermXX P φm φp Qm Qp E ε x t - corrTermT P φm φp Qm Qp E ε x t)
        - (P.Ap (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
            + corrTerm P φm φp Qm Qp E ε x t) x t ε
          - P.Ap (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) x t ε)
          * deriv (fun y => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε y t) x
        - P.Ap (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
            + corrTerm P φm φp Qm Qp E ε x t) x t ε
          * deriv (fun y => corrTerm P φm φp Qm Qp E ε y t) x
        - (P.fp (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
            + corrTerm P φm φp Qm Qp E ε x t) x t ε
          - P.fp (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) x t ε) :=
  Res_sub_right' (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E)
    i q hε hx (hUxx_right_of_pieces (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
      (Qp := Qp) (E := E) i q hε hx hφ hQ0 hreg) hUt
end DiplomPhysical.Pullback.ProtoR50
