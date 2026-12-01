import SingularPerturbation.FirstOrder.R45ResidualChain

open Set Filter MeasureTheory
open Diplom
open scoped Topology intervalIntegral ContDiff
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.ThirdCoefficients
open DiplomPhysical.Pullback.InterfaceJets
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.HalfLineResponse
open ParameterDerivativeContract
open DiplomPhysical.Pullback.ProtoR7Phys
open DiplomPhysical.Pullback.ProtoR11
open DiplomPhysical.Pullback.ProtoR12
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR26
open DiplomPhysical.Pullback.ProtoR27
open DiplomPhysical.Pullback.ProtoR28
open DiplomPhysical.Pullback.ProtoR29
open DiplomPhysical.Pullback.ProtoR32
open DiplomPhysical.Pullback.ProtoR36
open DiplomPhysical.Pullback.ProtoR6D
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
namespace DiplomPhysical.Pullback.ProtoR46
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
set_option maxHeartbeats 16000000 in
theorem Ux_left_eqOn (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : x ∈ Ioo (-1) (P.x0 t)) :
    (fun y => Ux (fun x t ε => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
        (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) ε y t)
      =ᶠ[𝓝 x] (fun y => (-(P.fm (φm y t) y t 0 / P.Am (φm y t) y t 0)
        + (1 / ε) * deriv (fun ξ => Qm ξ t) ((y - P.x0 t) / ε)
        + ε * ((RegularData.source P.Am P.fm
                (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
                (Function.uncurry φm) (y, t)
              - RegularData.weightW P.Am P.fm
                  (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
                  (Function.uncurry φm) (y, t) * regM P φm E y t)
              / RegularData.weightA P.Am (Function.uncurry φm) (y, t))
        + leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E)
            ((y - P.x0 t) / ε) t)) := by
  filter_upwards [Ioi_mem_nhds hx.1, Iio_mem_nhds hx.2] with y hy1 hy2
  exact (Un2_hasDerivAt_x_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q hε ⟨hy1, hy2⟩).deriv
set_option maxHeartbeats 16000000 in
theorem leftV_second_diff (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : x ∈ Ioo (-1) (P.x0 t)) :
    DifferentiableAt ℝ (fun y => leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
      (dMinus P φm φp Qm Qp E) ((y - P.x0 t) / ε) t) x := by
  have hξ : (x - P.x0 t) / ε < 0 := div_neg_of_neg_of_pos (by linarith [hx.2]) hε
  have hsp := ((physical_first_order_of_fixed (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q).minus.spatial t ((x - P.x0 t) / ε) hξ.le).2
  have hd : HasDerivAt (fun ξ => leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
      (dMinus P φm φp Qm Qp E) ξ t)
      (layerAx P.Am (Icc P.stateLo P.stateHi) P.x0 φm Qm ((x - P.x0 t) / ε) t
          * leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E)
              ((x - P.x0 t) / ε) t
        + layerA P.Am P.x0 φm Qm ((x - P.x0 t) / ε) t
          * leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E)
              ((x - P.x0 t) / ε) t
        + Hm P E φm Qm ((x - P.x0 t) / ε) t) ((x - P.x0 t) / ε) :=
    hsp.hasDerivAt (Iic_mem_nhds hξ)
  have hinner : DifferentiableAt ℝ (fun y : ℝ => (y - P.x0 t) / ε) x :=
    ((differentiableAt_id.sub_const (P.x0 t)).div_const ε)
  have hcomp : DifferentiableAt ℝ ((fun ξ => leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
      (dMinus P φm φp Qm Qp E) ξ t) ∘ fun y : ℝ => (y - P.x0 t) / ε) x :=
    hd.differentiableAt.comp x hinner
  simpa only [Function.comp_def] using hcomp
set_option maxHeartbeats 16000000 in
theorem hUxx_left_of_pieces (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : x ∈ Ioo (-1) (P.x0 t))
    (hφ : DifferentiableAt ℝ (fun y => -(P.fm (φm y t) y t 0 / P.Am (φm y t) y t 0)) x)
    (hQ0 : DifferentiableAt ℝ (fun y => deriv (fun ξ => Qm ξ t) ((y - P.x0 t) / ε)) x)
    (hreg : DifferentiableAt ℝ (fun y =>
      (RegularData.source P.Am P.fm
            (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
            (Function.uncurry φm) (y, t)
          - RegularData.weightW P.Am P.fm
              (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
              (Function.uncurry φm) (y, t) * regM P φm E y t)
          / RegularData.weightA P.Am (Function.uncurry φm) (y, t)) x) :
    HasDerivAt (fun y => Ux (fun x t ε => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
        (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) ε y t)
      (deriv (fun y => Ux (fun x t ε => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
        (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) ε y t) x) x := by
  have hV := leftV_second_diff (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
    (E := E) i q hε hx
  have hsum : DifferentiableAt ℝ (fun y =>
      (-(P.fm (φm y t) y t 0 / P.Am (φm y t) y t 0)
        + (1 / ε) * deriv (fun ξ => Qm ξ t) ((y - P.x0 t) / ε)
        + ε * ((RegularData.source P.Am P.fm
                (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
                (Function.uncurry φm) (y, t)
              - RegularData.weightW P.Am P.fm
                  (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
                  (Function.uncurry φm) (y, t) * regM P φm E y t)
              / RegularData.weightA P.Am (Function.uncurry φm) (y, t))
        + leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E)
            ((y - P.x0 t) / ε) t)) x :=
    ((hφ.add (hQ0.const_mul (1 / ε))).add (hreg.const_mul ε)).add hV
  exact (hsum.congr_of_eventuallyEq
    (Ux_left_eqOn (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
      (E := E) i q hε hx)).hasDerivAt
set_option maxHeartbeats 16000000 in
theorem Res_sub_left'' (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : x ∈ Ioo (-1) (P.x0 t)) {ut : ℝ}
    (hφ : DifferentiableAt ℝ (fun y => -(P.fm (φm y t) y t 0 / P.Am (φm y t) y t 0)) x)
    (hQ0 : DifferentiableAt ℝ (fun y => deriv (fun ξ => Qm ξ t) ((y - P.x0 t) / ε)) x)
    (hreg : DifferentiableAt ℝ (fun y =>
      (RegularData.source P.Am P.fm
            (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
            (Function.uncurry φm) (y, t)
          - RegularData.weightW P.Am P.fm
              (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
              (Function.uncurry φm) (y, t) * regM P φm E y t)
          / RegularData.weightA P.Am (Function.uncurry φm) (y, t)) x)
    (hUt : HasDerivAt (fun s => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
        (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε x s) ut t) :
    ResidualSide (fun u x t ε => P.Am u x t ε) (fun u x t ε => P.fm u x t ε)
        (fun x t ε => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
          + corrTerm P φm φp Qm Qp E ε x t) ε x t
      - ResidualSide (fun u x t ε => P.Am u x t ε) (fun u x t ε => P.fm u x t ε)
        (fun x t ε => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) ε x t
      = ε * (corrTermXX P φm φp Qm Qp E ε x t - corrTermT P φm φp Qm Qp E ε x t)
        - (P.Am (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
            + corrTerm P φm φp Qm Qp E ε x t) x t ε
          - P.Am (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) x t ε)
          * deriv (fun y => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε y t) x
        - P.Am (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
            + corrTerm P φm φp Qm Qp E ε x t) x t ε
          * deriv (fun y => corrTerm P φm φp Qm Qp E ε y t) x
        - (P.fm (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
            + corrTerm P φm φp Qm Qp E ε x t) x t ε
          - P.fm (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) x t ε) :=
  Res_sub_left' (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E)
    i q hε hx
    (hUxx_left_of_pieces (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
      (E := E) i q hε hx hφ hQ0 hreg) hUt
end DiplomPhysical.Pullback.ProtoR46
