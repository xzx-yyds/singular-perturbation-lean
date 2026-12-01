import SingularPerturbation.FirstOrder.R47Q0Second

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
open DiplomPhysical.Pullback.InterfaceJets
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.HalfLineResponse
open ParameterDerivativeContract
open DiplomPhysical.Pullback.ProtoR4Fix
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
namespace DiplomPhysical.Pullback.ProtoR48
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem leftClosed_mem_nhds (i : Inputs P φm φp p₀ E) {x t : ℝ} (hx : x ∈ Ioo (-1) (P.x0 t)) :
    leftClosed P.x0 ∈ 𝓝 (x, t) := by
  have hcont : Continuous (fun p : ℝ × ℝ => p.1 - P.x0 p.2) :=
    continuous_fst.sub (i.h.geometry.interface_continuous.comp continuous_snd)
  have hneg : (fun p : ℝ × ℝ => p.1 - P.x0 p.2) (x, t) < 0 := by
    simpa using sub_neg.mpr hx.2
  have h1 : {p : ℝ × ℝ | p.1 - P.x0 p.2 < 0} ∈ 𝓝 (x, t) :=
    hcont.isOpen_preimage _ isOpen_Iio |>.mem_nhds hneg
  have h2 : {p : ℝ × ℝ | -1 < p.1} ∈ 𝓝 (x, t) :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds hx.1
  have hsub : {p : ℝ × ℝ | p.1 - P.x0 p.2 < 0} ∩ {p : ℝ × ℝ | -1 < p.1} ⊆ leftClosed P.x0 := by
    rintro ⟨a, b⟩ ⟨hlt, hgt⟩
    exact ⟨hgt.le, sub_neg.mp hlt |>.le⟩
  exact mem_of_superset (inter_mem h1 h2) hsub
set_option maxHeartbeats 16000000 in
theorem phi_piece_diff (i : Inputs P φm φp p₀ E) (_q : Fixed P φm φp p₀ Qm Qp)
    {x t : ℝ} (hx : x ∈ Ioo (-1) (P.x0 t)) :
    DifferentiableAt ℝ (fun y => -(P.fm (φm y t) y t 0 / P.Am (φm y t) y t 0)) x := by
  have h13 : (1 : ℕ∞ω) ≤ 3 := by norm_num
  have h2n : (2 : ℕ∞ω) ≠ 0 := by norm_num
  let D := leftClosed P.x0
  let K := box P.stateLo P.stateHi E D
  have hDnhds : D ∈ 𝓝 (x, t) := leftClosed_mem_nhds (P := P) (φm := φm) (φp := φp) (E := E) i hx
  have hg3 : ContDiffOn ℝ 3 (Function.uncurry φm) D :=
    left_physical_c3 i.h i.hx i.sAm i.sfm i.hum
  have hφd : DifferentiableAt ℝ (fun y : ℝ => φm y t) x :=
    (i.h.ode_m (x, t) ⟨hx.1, hx.2⟩).differentiableAt
  let path : ℝ → BoxPoint := fun y => ((φm y t, y, t), 0)
  have hpathd : DifferentiableAt ℝ path x := by
    unfold path
    fun_prop

  have hA : {y : ℝ | φm y t ∈ Icc P.stateLo P.stateHi} ∈ 𝓝 x := by
    refine mem_of_superset (Ioo_mem_nhds hx.1 hx.2) ?_
    intro y hy
    exact i.h.range_m (y, t) ⟨hy.1.le, hy.2.le⟩

  have hB : {y : ℝ | (y, t) ∈ D} ∈ 𝓝 x := by
    have hc : ContinuousAt (fun y : ℝ => (y, t)) x := by fun_prop
    exact hc.preimage_mem_nhds hDnhds
  have hpre : path ⁻¹' K ∈ 𝓝 x := by
    refine mem_of_superset (inter_mem hA hB) ?_
    rintro y ⟨hy1, hy2⟩
    exact ⟨⟨⟨hy1.1, hy1.2⟩, hy2⟩, le_rfl, i.hE.le⟩
  have hmemK : ((φm x t, x, t), 0) ∈ K :=
    ⟨⟨i.h.range_m (x, t) ⟨hx.1.le, hx.2.le⟩, ⟨hx.1.le, hx.2.le⟩⟩, le_rfl, i.hE.le⟩
  have hfmd : DifferentiableWithinAt ℝ (full P.fm) K ((φm x t, x, t), 0) :=
    (i.hfm.differentiableOn h2n) _ hmemK
  have hAmd : DifferentiableWithinAt ℝ (full P.Am) K ((φm x t, x, t), 0) :=
    (i.hAm.differentiableOn h2n) _ hmemK
  have hfm_path : DifferentiableAt ℝ (fun y => P.fm (φm y t) y t 0) x := by
    have hc := DifferentiableWithinAt.comp (x := x) hfmd hpathd.differentiableWithinAt
      (fun y hy => hy)
    exact hc.differentiableAt hpre
  have hAm_path : DifferentiableAt ℝ (fun y => P.Am (φm y t) y t 0) x := by
    have hc := DifferentiableWithinAt.comp (x := x) hAmd hpathd.differentiableWithinAt
      (fun y hy => hy)
    exact hc.differentiableAt hpre
  have hne : P.Am (φm x t) x t 0 ≠ 0 :=
    (i.h.sign_m (x, t) ⟨hx.1.le, hx.2.le⟩).ne'
  exact (hfm_path.div hAm_path hne).neg
set_option maxHeartbeats 16000000 in
theorem hUxx_left_of_reg (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : x ∈ Ioo (-1) (P.x0 t))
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
        (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) ε y t) x) x :=
  hUxx_left_of_pieces (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
    (E := E) i q hε hx (phi_piece_diff (P := P) (φm := φm) (φp := φp) (p₀ := p₀) i q hx)
    (Q0_second_diff (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
      (E := E) i q hε hx) hreg
set_option maxHeartbeats 16000000 in
theorem Res_sub_left3 (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : x ∈ Ioo (-1) (P.x0 t)) {ut : ℝ}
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
  Res_sub_left'' (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E)
    i q hε hx (phi_piece_diff (P := P) (φm := φm) (φp := φp) (p₀ := p₀) i q hx)
    (Q0_second_diff (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
      (E := E) i q hε hx) hreg hUt
end DiplomPhysical.Pullback.ProtoR48
