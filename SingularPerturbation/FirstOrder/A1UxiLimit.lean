import SingularPerturbation.FirstOrder.A1Combined
import SingularPerturbation.FirstOrder.A1UxiDiff2
import SingularPerturbation.FirstOrder.R39FinalBound

open Set Filter
open Diplom
open scoped Topology
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR12
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR38
open DiplomPhysical.Pullback.ProtoR39
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.HalfLineResponse
open DiplomPhysical.Pullback.A1Loc
open DiplomPhysical.Pullback.A1P1
open DiplomPhysical.Pullback.A1Slope
open DiplomPhysical.Pullback.A1StateWindow
open DiplomPhysical.Pullback.A1UxiDiff2
open ParameterDerivativeContract
namespace DiplomPhysical.Pullback.A1UxiLimit
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem tendsto_smul_of_abs_le {R : ℝ → ℝ} {M : ℝ}
    (hR : ∀ᶠ s in 𝓝[>] (0 : ℝ), |R s| ≤ M) :
    Tendsto (fun s : ℝ => s * R s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hsM : Tendsto (fun s : ℝ => s * M) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hid.mul_const M
  have hneg : Tendsto (fun s : ℝ => -(s * M)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hsM.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg hsM ?_ ?_
  · filter_upwards [hR, self_mem_nhdsWithin] with s hR' hs
    rw [show -(s * M) = s * (-M) by ring]
    exact mul_le_mul_of_nonneg_left (neg_le_of_abs_le hR') hs.le
  · filter_upwards [hR, self_mem_nhdsWithin] with s hR' hs
    exact mul_le_mul_of_nonneg_left (le_of_abs_le hR') hs.le
theorem eventually_side (i : Inputs P φm φp p₀ E) (t : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ P.x0 t + s * ξ ∈ Ioo (-1 : ℝ) (P.x0 t) := by
  have hx0gt : (-1 : ℝ) < P.x0 t := (i.h.geometry.interface_inside t).1
  have hc : 0 < (P.x0 t + 1) / (-ξ) := div_pos (by linarith) (by linarith)
  have hc' : Iio ((P.x0 t + 1) / (-ξ)) ∈ 𝓝[>] (0 : ℝ) :=
    mem_of_superset (inter_mem_nhdsWithin (Ioi (0 : ℝ)) (Iio_mem_nhds hc)) (fun s hs => hs.2)
  filter_upwards [hc', self_mem_nhdsWithin] with s hlt hs
  refine ⟨hs, ?_, ?_⟩
  · have h1 : s * ξ > ((P.x0 t + 1) / (-ξ)) * ξ := mul_lt_mul_of_neg_right hlt hξ
    have h2 : ((P.x0 t + 1) / (-ξ)) * ξ = -(P.x0 t + 1) := by
      field_simp [hξ.ne]
    linarith
  · have : s * ξ < 0 := mul_neg_of_pos_of_neg hs hξ
    linarith
theorem midRatio_bound (i : Inputs P φm φp p₀ E) (t : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    ∃ M ≥ 0, ∀ᶠ s in 𝓝[>] (0 : ℝ),
      |(RegularData.source P.Am P.fm
            (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
            (Function.uncurry φm) (P.x0 t + s * ξ, t)
          - RegularData.weightW P.Am P.fm
              (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
              (Function.uncurry φm) (P.x0 t + s * ξ, t)
              * regM P φm E (P.x0 t + s * ξ) t)
          / RegularData.weightA P.Am (Function.uncurry φm) (P.x0 t + s * ξ, t)| ≤ M := by
  obtain ⟨M, hM0, hM⟩ := GL_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  refine ⟨M, hM0, ?_⟩
  filter_upwards [eventually_side (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    i t hξ] with s hs
  obtain ⟨-, hx⟩ := hs
  have hmem : (P.x0 t + s * ξ - (-1)) / (P.x0 t - (-1)) ∈ spatialInterval :=
    (chartL_mem (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i hx).1
  have hbound := hM ((P.x0 t + s * ξ - (-1)) / (P.x0 t - (-1))) hmem t
  have hchart := chartL_regRat (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i hx
  rw [hchart]
  linarith [abs_nonneg (-(FL P φm ((P.x0 t + s * ξ - (-1)) / (P.x0 t - (-1))) t
    / AL P φm ((P.x0 t + s * ξ - (-1)) / (P.x0 t - (-1))) t))]
theorem midTerm_tendsto (i : Inputs P φm φp p₀ E) (t : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    Tendsto (fun s : ℝ => s * ((RegularData.source P.Am P.fm
          (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
          (Function.uncurry φm) (P.x0 t + s * ξ, t)
        - RegularData.weightW P.Am P.fm
            (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
            (Function.uncurry φm) (P.x0 t + s * ξ, t)
            * regM P φm E (P.x0 t + s * ξ) t)
        / RegularData.weightA P.Am (Function.uncurry φm) (P.x0 t + s * ξ, t)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨M, -, hM⟩ := midRatio_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    i t hξ
  exact tendsto_smul_of_abs_le hM
theorem firstTerm_tendsto (i : Inputs P φm φp p₀ E) (t : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    Tendsto (fun s : ℝ => -P.fm (φm (P.x0 t + s * ξ) t) (P.x0 t + s * ξ) t 0
        / P.Am (φm (P.x0 t + s * ξ) t) (P.x0 t + s * ξ) t 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t)) :=
  (left_slope_tendsto (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t).comp
    (path_tendsto_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t hξ)
theorem Uxi_diff_quot_tendsto (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (t : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    Tendsto (fun s : ℝ => (Uxi (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s
        - Uxi (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t 0) / s)
      (𝓝[>] (0 : ℝ))
      (𝓝 (slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t
        + leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
            (dMinus P φm φp Qm Qp E) ξ t)) := by
  have hfirst := firstTerm_tendsto (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t hξ
  have hmid := midTerm_tendsto (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t hξ
  have hsum : Tendsto (fun s : ℝ =>
        -P.fm (φm (P.x0 t + s * ξ) t) (P.x0 t + s * ξ) t 0
          / P.Am (φm (P.x0 t + s * ξ) t) (P.x0 t + s * ξ) t 0
        + s * ((RegularData.source P.Am P.fm
              (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
              (Function.uncurry φm) (P.x0 t + s * ξ, t)
            - RegularData.weightW P.Am P.fm
                (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
                (Function.uncurry φm) (P.x0 t + s * ξ, t)
                * regM P φm E (P.x0 t + s * ξ) t)
            / RegularData.weightA P.Am (Function.uncurry φm) (P.x0 t + s * ξ, t))
        + leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
            (dMinus P φm φp Qm Qp E) ξ t)
      (𝓝[>] (0 : ℝ))
      (𝓝 (slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t
        + leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
            (dMinus P φm φp Qm Qp E) ξ t)) := by
    simpa using (hfirst.add hmid).add
      (tendsto_const_nhds : Tendsto
        (fun _ : ℝ => leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
          (dMinus P φm φp Qm Qp E) ξ t) (𝓝[>] (0 : ℝ)) (𝓝 (leftV
            (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
            (dMinus P φm φp Qm Qp E) ξ t)))
  refine hsum.congr' ?_
  filter_upwards [eventually_side (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    i t hξ] with s hs
  obtain ⟨hs0, hx⟩ := hs
  exact (Uxi_diff_quot_eq (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
    (E := E) i q t hs0 hξ hx).symm
theorem hasDerivWithinAt_Icc_zero_of_tendsto {f : ℝ → ℝ} {c δ : ℝ}
    (h : Tendsto (fun s : ℝ => (f s - f 0) / s) (𝓝[>] (0 : ℝ)) (𝓝 c)) :
    HasDerivWithinAt f c (Icc (0 : ℝ) δ) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hset : Icc (0 : ℝ) δ \ {0} = Ioc (0 : ℝ) δ := by
    ext x
    simp only [Set.mem_sdiff, mem_Icc, mem_singleton_iff, mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨lt_of_le_of_ne h1 (Ne.symm h3), h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1.le, h2⟩, ne_of_gt h1⟩
  rw [hset]
  have hmono : 𝓝[Ioc (0 : ℝ) δ] (0 : ℝ) ≤ 𝓝[>] (0 : ℝ) :=
    nhdsWithin_mono 0 (fun x hx => hx.1)
  refine (h.mono_left hmono).congr' ?_
  filter_upwards with y
  simp only [_root_.slope, vsub_eq_sub, sub_zero, smul_eq_mul, div_eq_inv_mul]
theorem Uxi_hasDerivWithinAt_window (i : Inputs P φm φp p₀ E)
    (q : Fixed P φm φp p₀ Qm Qp) (t : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    ∃ δ > 0, δ ≤ E ∧ ∀ δ' : ℝ, δ' ≤ δ →
      HasDerivWithinAt
        (fun s : ℝ => Uxi (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
        (slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t
          + deriv (fun z : ℝ => QlayM P φm φp Qm Qp E 1 z t) ξ)
        (Icc (0 : ℝ) δ') 0 := by
  have hj := (physical_first_order_of_fixed (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q).minus.spatial t
  have hYV : deriv (fun z : ℝ => QlayM P φm φp Qm Qp E 1 z t) ξ
      = leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
          (dMinus P φm φp Qm Qp E) ξ t :=
    ((hj ξ hξ.le).1.hasDerivAt (Iic_mem_nhds hξ)).deriv
  have hlim := Uxi_diff_quot_tendsto (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q t hξ
  have hlim' : Tendsto (fun s : ℝ =>
        (Uxi (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s
          - Uxi (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t 0) / s)
      (𝓝[>] (0 : ℝ))
      (𝓝 (slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t
        + deriv (fun z : ℝ => QlayM P φm φp Qm Qp E 1 z t) ξ)) := by
    rw [hYV]
    exact hlim
  refine ⟨min E 1, lt_min i.hE one_pos, min_le_left _ _, ?_⟩
  intro δ' hδ'le
  exact hasDerivWithinAt_Icc_zero_of_tendsto hlim'
theorem window_Uxi_jet_and_range (i : Inputs P φm φp p₀ E)
    (q : Fixed P φm φp p₀ Qm Qp) (hE : 0 < E) (t : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    ∃ δ > 0, δ ≤ E ∧
      (∀ s ∈ Icc (0 : ℝ) δ, (P.x0 t + s * ξ, t) ∈ leftClosed P.x0 ∧
        UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s
          ∈ Icc P.stateLo P.stateHi) ∧
      HasDerivWithinAt
        (fun s : ℝ => Uxi (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
        (slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t
          + deriv (fun z : ℝ => QlayM P φm φp Qm Qp E 1 z t) ξ)
        (Icc (0 : ℝ) δ) 0 := by
  obtain ⟨δu, hδu, hδuE, hjet⟩ := Uxi_hasDerivWithinAt_window (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q t hξ
  obtain ⟨δr, hδr, hδrE, hrange⟩ := left_state_mem (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hE t hξ
  set δ : ℝ := min (δu / 2) δr with hδdef
  have hδpos : 0 < δ := lt_min (by linarith) hδr
  have hδle_half : δ ≤ δu / 2 := min_le_left _ _
  have hδlt : δ < δu := lt_of_le_of_lt hδle_half (by linarith)
  have hδler : δ ≤ δr := min_le_right _ _
  have hδE : δ ≤ E := hδler.trans hδrE
  refine ⟨δ, hδpos, hδE, fun s hs => hrange s ⟨hs.1, hs.2.trans hδler⟩, ?_⟩
  exact hjet δ hδlt.le
end DiplomPhysical.Pullback.A1UxiLimit
