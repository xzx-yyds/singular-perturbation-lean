import SingularPerturbation.FirstOrder.R35LinOp

open Set Filter MeasureTheory
open scoped Topology intervalIntegral ContDiff
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.SecondCoefficients
open DiplomPhysical.Pullback.JointCTwo
open DiplomPhysical.Pullback.LayerForcing
open DiplomPhysical.Pullback.WeightedSource
open DiplomPhysical.Pullback.HalfLineResponse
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
namespace DiplomPhysical.Pullback.ProtoR36
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem Un2_eq_branch_left {ε : ℝ} (_hε : 0 < ε) {x t : ℝ} (hx : x < P.x0 t) :
    Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
        (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
      = φm x t + Qm ((x - P.x0 t) / ε) t
        + ε * (regM P φm E x t
            + leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E)
                ((x - P.x0 t) / ε) t) := by
  rw [Diplom.Un2_one_eq_Upiece]
  simp only [Diplom.Upiece, hx, ite_true]
  rw [PaperUint_one_zero]
  simp only [ubarM, QlayM, Diplom.xi]
theorem Un2_eq_branch_right {ε : ℝ} (_hε : 0 < ε) {x t : ℝ} (hx : P.x0 t < x) :
    Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
        (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
      = φp x t + Qp ((x - P.x0 t) / ε) t
        + ε * (regP P φp E x t
            + outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E)
                ((x - P.x0 t) / ε) t) := by
  rw [Diplom.Un2_one_eq_Upiece]
  have hlt : ¬ (x < P.x0 t) := not_lt.mpr hx.le
  simp only [Diplom.Upiece, hlt, ite_false]
  rw [PaperUint_one_zero]
  simp only [ubarP, QlayP, Diplom.xi]
set_option maxHeartbeats 16000000 in
theorem Un2_x_of_parts_left (_i : Inputs P φm φp p₀ E) (_q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : x ∈ Ioo (-1) (P.x0 t))
    {Dφ DQ DR DY : ℝ}
    (hφ : HasDerivAt (fun y => φm y t) Dφ x)
    (hQ : HasDerivAt (fun y => Qm ((y - P.x0 t) / ε) t) DQ x)
    (hR : HasDerivAt (fun y => regM P φm E y t) DR x)
    (hY : HasDerivAt (fun y => leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
      (dMinus P φm φp Qm Qp E) ((y - P.x0 t) / ε) t) DY x) :
    HasDerivAt (fun y => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
        (QlayP P φm φp Qm Qp E) 1 P.x0 ε y t)
      (Dφ + DQ + ε * (DR + DY)) x := by
  have hnb : ∀ᶠ y in 𝓝 x, y < P.x0 t := Iio_mem_nhds hx.2
  have hev : (fun y => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
        (QlayP P φm φp Qm Qp E) 1 P.x0 ε y t)
      =ᶠ[𝓝 x] (fun y => φm y t + Qm ((y - P.x0 t) / ε) t
        + ε * (regM P φm E y t
            + leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E)
                ((y - P.x0 t) / ε) t)) := by
    filter_upwards [hnb] with y hy
    exact Un2_eq_branch_left (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (E := E) hε hy
  have hmain : HasDerivAt (fun y => φm y t + Qm ((y - P.x0 t) / ε) t
      + ε * (regM P φm E y t
          + leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E)
              ((y - P.x0 t) / ε) t)) (Dφ + DQ + ε * (DR + DY)) x := by
    have h := ((hφ.add hQ).add ((hR.add hY).const_mul ε))
    convert h using 1
  exact (Filter.EventuallyEq.hasDerivAt_iff hev).mpr hmain
theorem Un2_x_part_phi_left (i : Inputs P φm φp p₀ E) {x t : ℝ} (hx : x ∈ Ioo (-1) (P.x0 t)) :
    HasDerivAt (fun y => φm y t) (-(P.fm (φm x t) x t 0 / P.Am (φm x t) x t 0)) x := by
  simpa only [neg_div] using i.h.ode_m (x, t) ⟨hx.1, hx.2⟩
set_option maxHeartbeats 8000000 in
theorem Un2_x_part_Q0_left (_i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : x ∈ Ioo (-1) (P.x0 t)) :
    HasDerivAt (fun y => Qm ((y - P.x0 t) / ε) t)
      ((1 / ε) * deriv (fun ξ => Qm ξ t) ((x - P.x0 t) / ε)) x := by
  have hξneg : (x - P.x0 t) / ε < 0 := div_neg_of_neg_of_pos (by linarith [hx.2]) hε
  have hinner : HasDerivAt (fun y : ℝ => (y - P.x0 t) / ε) (1 / ε) x :=
    ((hasDerivAt_id x).sub_const (P.x0 t)).div_const ε
  have hQ := (q.L t).first_integral ((x - P.x0 t) / ε) hξneg.le
  have hQo : HasDerivAt (fun ξ => Qm ξ t) (deriv (fun ξ => Qm ξ t) ((x - P.x0 t) / ε))
      ((x - P.x0 t) / ε) := by
    rw [hQ.deriv]; exact hQ
  have h := HasDerivAt.comp x hQo hinner
  simpa only [Function.comp_def, mul_comm] using h
set_option maxHeartbeats 8000000 in
theorem Un2_x_part_reg_left (i : Inputs P φm φp p₀ E) {x t : ℝ} (hx : x ∈ Ioo (-1) (P.x0 t)) :
    HasDerivAt (fun y => regM P φm E y t)
      ((RegularData.source P.Am P.fm
            (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
            (Function.uncurry φm) (x, t)
          - RegularData.weightW P.Am P.fm
              (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
              (Function.uncurry φm) (x, t) * regM P φm E x t)
          / RegularData.weightA P.Am (Function.uncurry φm) (x, t)) x := by
  have h23 : (2 : ℕ∞ω) ≤ 3 := by norm_num
  have hx1 : (-1 : ℝ) < x := hx.1
  have hx2 : x < P.x0 t := hx.2
  have hd : (0:ℝ) < P.x0 t - (-1) := by linarith
  have hsol := left_correction (P := P) (φm := φm) (φp := φp) (E := E) i.h i.hE
    (i.hx.of_le h23) (i.hum.of_le h23) i.hAm i.hfm i.pAm i.pfm
  have hmem : (x - (-1)) / (P.x0 t - (-1)) ∈ Ioo (0:ℝ) 1 := by
    refine ⟨div_pos (by linarith) hd, ?_⟩
    rw [div_lt_one hd]
    linarith
  exact hsol.2.2.2 x t hmem
end DiplomPhysical.Pullback.ProtoR36
