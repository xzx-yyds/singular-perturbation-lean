import SingularPerturbation.FirstOrder.R36WeightedGrad

open Set Filter MeasureTheory
open scoped Topology intervalIntegral ContDiff
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.JointCThree
open DiplomPhysical.Pullback.ThirdCoefficients
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.SecondCoefficients
open DiplomPhysical.Pullback.JointCTwo
open DiplomPhysical.Pullback.LayerForcing
open DiplomPhysical.Pullback.WeightedSource
open DiplomPhysical.Pullback.HalfLineResponse
open DiplomPhysical.Pullback.InterfaceJets
open DiplomPhysical.Pullback.ProtoR7
open DiplomPhysical.Pullback.ProtoR7Phys
open DiplomPhysical.Pullback.ProtoR11
open DiplomPhysical.Pullback.ProtoR12
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR24
open DiplomPhysical.Pullback.ProtoR25
open DiplomPhysical.Pullback.ProtoR26
open DiplomPhysical.Pullback.ProtoR27
open DiplomPhysical.Pullback.ProtoR28
open DiplomPhysical.Pullback.ProtoR29
open DiplomPhysical.Pullback.ProtoR30
open DiplomPhysical.Pullback.ProtoR31
open DiplomPhysical.Pullback.ProtoR32
open DiplomPhysical.Pullback.ProtoR33
open DiplomPhysical.Pullback.ProtoR34
open DiplomPhysical.Pullback.ProtoR35
open DiplomPhysical.Pullback.ProtoR36
open DiplomPhysical.Pullback.ProtoR6D
namespace DiplomPhysical.Pullback.ProtoR37
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem Q0_slope_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C > 0, ∀ t ξ, (ξ ≤ 0 → |deriv (fun z => Qm z t) ξ| ≤ C)
      ∧ (0 ≤ ξ → |deriv (fun z => Qp z t) ξ| ≤ C) := by
  obtain ⟨C, hC, k, hk, hb⟩ := Phi_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q
  refine ⟨C, hC, fun t ξ => ⟨fun hξ => ?_, fun hξ => ?_⟩⟩
  · refine ((hb t ξ).1 hξ).trans ?_
    exact mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr (by nlinarith [hk, abs_nonneg ξ]))
  · refine ((hb t ξ).2 hξ).trans ?_
    exact mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr (by nlinarith [hk, abs_nonneg ξ]))
set_option maxHeartbeats 8000000 in
theorem Y_compose_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : x < P.x0 t) :
    HasDerivAt (fun y => leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
        (dMinus P φm φp Qm Qp E) ((y - P.x0 t) / ε) t)
      (leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E)
        ((x - P.x0 t) / ε) t * (1 / ε)) x := by
  set Y : ℝ → ℝ := fun u => leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
    (dMinus P φm φp Qm Qp E) u t with hY
  set V : ℝ → ℝ := fun u => leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
    (dMinus P φm φp Qm Qp E) u t with hV
  set a : ℝ := (x - P.x0 t) / ε with ha
  have ha_neg : a < 0 := by
    rw [ha]
    exact div_neg_of_neg_of_pos (by linarith) hε
  have hj : HasDerivWithinAt Y (V a) (Iic 0) a := by
    have h := ((physical_first_order_of_fixed (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (Qm := Qm) (Qp := Qp) (E := E) i q).minus).spatial t a ha_neg.le
    exact h.1
  have hjd : HasDerivAt Y (V a) a := hj.hasDerivAt (Iic_mem_nhds ha_neg)
  have hinner : HasDerivAt (fun y : ℝ => (y - P.x0 t) / ε) (1 / ε) x :=
    ((hasDerivAt_id x).sub_const (P.x0 t)).div_const ε
  have hc := HasDerivAt.comp_of_eq x hjd hinner (by rw [ha])
  simpa only [Function.comp_def, hY, hV, ha] using hc
set_option maxHeartbeats 8000000 in
theorem Y_compose_right (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : P.x0 t < x) :
    HasDerivAt (fun y => outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp)
        (dPlus P φm φp Qm Qp E) ((y - P.x0 t) / ε) t)
      (outwardV (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E)
        ((x - P.x0 t) / ε) t * (1 / ε)) x := by
  set Y : ℝ → ℝ := fun u => outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp)
    (dPlus P φm φp Qm Qp E) u t with hY
  set V : ℝ → ℝ := fun u => outwardV (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp)
    (dPlus P φm φp Qm Qp E) u t with hV
  set a : ℝ := (x - P.x0 t) / ε with ha
  have ha_pos : 0 < a := by
    rw [ha]
    exact div_pos (by linarith) hε
  have hj : HasDerivWithinAt Y (V a) (Ici 0) a := by
    have h := ((physical_first_order_of_fixed (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (Qm := Qm) (Qp := Qp) (E := E) i q).plus).spatial t a ha_pos.le
    exact h.1
  have hjd : HasDerivAt Y (V a) a := hj.hasDerivAt (Ici_mem_nhds ha_pos)
  have hinner : HasDerivAt (fun y : ℝ => (y - P.x0 t) / ε) (1 / ε) x :=
    ((hasDerivAt_id x).sub_const (P.x0 t)).div_const ε
  have hc := HasDerivAt.comp_of_eq x hjd hinner (by rw [ha])
  simpa only [Function.comp_def, hY, hV, ha] using hc
set_option maxHeartbeats 16000000 in
theorem Un2_hasDerivAt_x_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : x ∈ Ioo (-1) (P.x0 t)) :
    HasDerivAt (fun y => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
        (QlayP P φm φp Qm Qp E) 1 P.x0 ε y t)
      (-(P.fm (φm x t) x t 0 / P.Am (φm x t) x t 0)
        + (1 / ε) * deriv (fun ξ => Qm ξ t) ((x - P.x0 t) / ε)
        + ε * ((RegularData.source P.Am P.fm
              (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
              (Function.uncurry φm) (x, t)
            - RegularData.weightW P.Am P.fm
                (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
                (Function.uncurry φm) (x, t) * regM P φm E x t)
            / RegularData.weightA P.Am (Function.uncurry φm) (x, t))
        + leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E)
            ((x - P.x0 t) / ε) t) x := by
  have h := Un2_x_of_parts_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
    (E := E) i q hε hx
    (Un2_x_part_phi_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i hx)
    (Un2_x_part_Q0_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E)
      i q hε hx)
    (Un2_x_part_reg_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i hx)
    (Y_compose_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E)
      i q hε (by linarith [hx.2]))
  convert h using 1
  field_simp
  ring
theorem Un2_x_part_phi_right (i : Inputs P φm φp p₀ E) {x t : ℝ} (hx : x ∈ Ioo (P.x0 t) 1) :
    HasDerivAt (fun y => φp y t) (-(P.fp (φp x t) x t 0 / P.Ap (φp x t) x t 0)) x := by
  simpa only [neg_div] using i.h.ode_p (x, t) ⟨hx.1, hx.2⟩
set_option maxHeartbeats 8000000 in
theorem Un2_x_part_Q0_right (_i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : x ∈ Ioo (P.x0 t) 1) :
    HasDerivAt (fun y => Qp ((y - P.x0 t) / ε) t)
      ((1 / ε) * deriv (fun ξ => Qp ξ t) ((x - P.x0 t) / ε)) x := by
  have hξpos : 0 < (x - P.x0 t) / ε := div_pos (by linarith [hx.1]) hε
  have hinner : HasDerivAt (fun y : ℝ => (y - P.x0 t) / ε) (1 / ε) x :=
    ((hasDerivAt_id x).sub_const (P.x0 t)).div_const ε
  have hQ := (q.R t).first_integral ((x - P.x0 t) / ε) hξpos.le
  have hQo : HasDerivAt (fun ξ => Qp ξ t) (deriv (fun ξ => Qp ξ t) ((x - P.x0 t) / ε))
      ((x - P.x0 t) / ε) := by
    rw [hQ.deriv]; exact hQ
  have h := HasDerivAt.comp x hQo hinner
  simpa only [Function.comp_def, mul_comm] using h
set_option maxHeartbeats 8000000 in
theorem Un2_x_part_reg_right (i : Inputs P φm φp p₀ E) {x t : ℝ} (hx : x ∈ Ioo (P.x0 t) 1) :
    HasDerivAt (fun y => regP P φp E y t)
      ((RegularData.source P.Ap P.fp
            (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
            (Function.uncurry φp) (x, t)
          - RegularData.weightW P.Ap P.fp
              (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
              (Function.uncurry φp) (x, t) * regP P φp E x t)
          / RegularData.weightA P.Ap (Function.uncurry φp) (x, t)) x := by
  have h23 : (2 : ℕ∞ω) ≤ 3 := by norm_num
  have hx1 : P.x0 t < x := hx.1
  have hx2 : x < 1 := hx.2
  have hd : P.x0 t - 1 < 0 := by linarith
  have hsol := right_correction (P := P) (φm := φm) (φp := φp) (E := E) i.h i.hE
    (i.hx.of_le h23) (i.hup.of_le h23) i.hAp i.hfp i.pAp i.pfp
  have hmem : (x - 1) / (P.x0 t - 1) ∈ Ioo (0:ℝ) 1 := by
    refine ⟨div_pos_of_neg_of_neg (by linarith) hd, ?_⟩
    rw [div_lt_one_of_neg hd]
    linarith
  exact hsol.2.2.2 x t hmem
set_option maxHeartbeats 16000000 in
theorem Un2_x_of_parts_right (_i : Inputs P φm φp p₀ E) (_q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : x ∈ Ioo (P.x0 t) 1)
    {Dφ DQ DR DY : ℝ}
    (hφ : HasDerivAt (fun y => φp y t) Dφ x)
    (hQ : HasDerivAt (fun y => Qp ((y - P.x0 t) / ε) t) DQ x)
    (hR : HasDerivAt (fun y => regP P φp E y t) DR x)
    (hY : HasDerivAt (fun y => outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp)
      (dPlus P φm φp Qm Qp E) ((y - P.x0 t) / ε) t) DY x) :
    HasDerivAt (fun y => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
        (QlayP P φm φp Qm Qp E) 1 P.x0 ε y t)
      (Dφ + DQ + ε * (DR + DY)) x := by
  have hnb : ∀ᶠ y in 𝓝 x, P.x0 t < y := Ioi_mem_nhds hx.1
  have hev : (fun y => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
        (QlayP P φm φp Qm Qp E) 1 P.x0 ε y t)
      =ᶠ[𝓝 x] (fun y => φp y t + Qp ((y - P.x0 t) / ε) t
        + ε * (regP P φp E y t
            + outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E)
                ((y - P.x0 t) / ε) t)) := by
    filter_upwards [hnb] with y hy
    exact Un2_eq_branch_right (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (E := E) hε hy
  have hmain : HasDerivAt (fun y => φp y t + Qp ((y - P.x0 t) / ε) t
      + ε * (regP P φp E y t
          + outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E)
              ((y - P.x0 t) / ε) t)) (Dφ + DQ + ε * (DR + DY)) x := by
    have h := ((hφ.add hQ).add ((hR.add hY).const_mul ε))
    convert h using 1
  exact (Filter.EventuallyEq.hasDerivAt_iff hev).mpr hmain
set_option maxHeartbeats 16000000 in
theorem Un2_hasDerivAt_x_right (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : x ∈ Ioo (P.x0 t) 1) :
    HasDerivAt (fun y => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
        (QlayP P φm φp Qm Qp E) 1 P.x0 ε y t)
      (-(P.fp (φp x t) x t 0 / P.Ap (φp x t) x t 0)
        + (1 / ε) * deriv (fun ξ => Qp ξ t) ((x - P.x0 t) / ε)
        + ε * ((RegularData.source P.Ap P.fp
              (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
              (Function.uncurry φp) (x, t)
            - RegularData.weightW P.Ap P.fp
                (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
                (Function.uncurry φp) (x, t) * regP P φp E x t)
            / RegularData.weightA P.Ap (Function.uncurry φp) (x, t))
        + outwardV (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E)
            ((x - P.x0 t) / ε) t) x := by
  have h := Un2_x_of_parts_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
    (E := E) i q hε hx
    (Un2_x_part_phi_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i hx)
    (Un2_x_part_Q0_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E)
      i q hε hx)
    (Un2_x_part_reg_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i hx)
    (Y_compose_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E)
      i q hε hx.1)
  convert h using 1
  field_simp
  ring
noncomputable def phiChartL (P : EquationData) (φm : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun s t => φm (coordinate (-1) P.x0 s t) t
noncomputable def fullFmL (P : EquationData) (φm : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun s t => RegularData.full P.fm
    ((φm (coordinate (-1) P.x0 s t) t, coordinate (-1) P.x0 s t, t), (0:ℝ))
noncomputable def fullAmL (P : EquationData) (φm : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun s t => RegularData.full P.Am
    ((φm (coordinate (-1) P.x0 s t) t, coordinate (-1) P.x0 s t, t), (0:ℝ))
theorem chart_continuous_phi (i : Inputs P φm φp p₀ E) :
    ContinuousOn (fun p : ℝ × ℝ => φm (coordinate (-1) P.x0 p.1 p.2) p.2) strip := by
  have hg : ContDiffOn ℝ 2 (Function.uncurry φm) (leftClosed P.x0) :=
    (left_physical_c3 i.h i.hx i.sAm i.sfm i.hum).of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)
  have hmap : ContinuousOn (fun p : ℝ × ℝ => (coordinate (-1) P.x0 p.1 p.2, p.2)) strip := by
    have hxq : Continuous (fun q : ℝ × ℝ => P.x0 q.2) :=
      i.h.geometry.interface_continuous.comp continuous_snd
    have : Continuous (fun p : ℝ × ℝ => (coordinate (-1) P.x0 p.1 p.2, p.2)) := by
      unfold coordinate
      exact (continuous_const.add (continuous_fst.mul (hxq.sub continuous_const))).prodMk continuous_snd
    exact this.continuousOn
  have hmem : ∀ p ∈ strip, (coordinate (-1) P.x0 p.1 p.2, p.2) ∈ leftClosed P.x0 := by
    intro p hp
    exact coordinate_left_closed _ p.1 p.2 (i.h.geometry.interface_inside p.2).1 hp.1
  have h := hg.continuousOn.comp hmap hmem
  exact h
end DiplomPhysical.Pullback.ProtoR37
