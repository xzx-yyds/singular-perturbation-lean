import SingularPerturbation.FirstOrder.A1UxixiLimit
import SingularPerturbation.FirstOrder.R37FullUn2

open Set Filter MeasureTheory
open Diplom
open scoped Topology ContDiff
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR12
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR25
open DiplomPhysical.Pullback.ProtoR26
open DiplomPhysical.Pullback.ProtoR38
open DiplomPhysical.Pullback.ProtoR39
open DiplomPhysical.Pullback.ProtoR40
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.HalfLineResponse
open DiplomPhysical.Pullback.JointCThree
open ParameterDerivativeContract
open DiplomPhysical.Pullback.ProtoR64
namespace DiplomPhysical.Pullback.A1RightBase
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem path_tendsto_right (P : EquationData) (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun s : ℝ => P.x0 t + s * ξ) (𝓝[>] (0 : ℝ)) (𝓝[>] (P.x0 t)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hlin : Tendsto (fun s : ℝ => s * ξ) (𝓝[>] (0 : ℝ)) (𝓝 (0 * ξ)) :=
      (tendsto_id.mul_const ξ).mono_left nhdsWithin_le_nhds
    simpa using hlin.const_add (P.x0 t)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : 0 < s := hs
    exact show P.x0 t < P.x0 t + s * ξ from by nlinarith
theorem regP_path_tendsto (i : Inputs P φm φp p₀ E) (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun s : ℝ => regP P φp E (P.x0 t + s * ξ) t) (𝓝[>] (0 : ℝ))
      (𝓝 (Vp P E φp t)) :=
  (ProtoR25.regP_tendsto_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t).comp
    (path_tendsto_right P t hξ)
theorem phiP_path_tendsto (i : Inputs P φm φp p₀ E) (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun s : ℝ => φp (P.x0 t + s * ξ) t) (𝓝[>] (0 : ℝ)) (𝓝 (φp (P.x0 t) t)) :=
  (ProtoR25.phiP_tendsto_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t).comp
    (path_tendsto_right P t hξ)
theorem k1V0_mem_right (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) (t : ℝ)
    {ξ : ℝ} (hξ : 0 < ξ) :
    P.stateLo < φp (P.x0 t) t + Qp ξ t ∧ φp (P.x0 t) t + Qp ξ t < P.stateHi := by
  obtain ⟨hQle, hQneg⟩ := (q.R t).amplitude ξ hξ.le
  have hm : (P.x0 t, t) ∈ rightClosed P.x0 := ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩
  obtain ⟨-, hhi⟩ := i.h.range_p (P.x0 t, t) hm
  obtain ⟨hp0, -⟩ := p0_mem_state_strict (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t
  exact ⟨by linarith, by linarith⟩
theorem UintFun_zero_val_right (_i : Inputs P φm φp p₀ E) (_q : Fixed P φm φp p₀ Qm Qp)
    (t : ℝ) (ξ : ℝ) :
    UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t 0
      = φp (P.x0 t) t + Qp ξ t := by
  rw [UintFun_zero, ubarP, QlayP]
theorem UintFun_expand_right (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (ξ t s : ℝ) :
    UintFun ubar Q 1 x0 ξ t s
      = (ubar 0 (x0 t + s * ξ) t + Q 0 ξ t) + s * (ubar 1 (x0 t + s * ξ) t + Q 1 ξ t) := by
  unfold UintFun
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  norm_num
theorem UintFun_actual_expand_right (_i : Inputs P φm φp p₀ E)
    (_q : Fixed P φm φp p₀ Qm Qp) (t s : ℝ) :
    UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
      = φp (P.x0 t + s * ξ) t + Qp ξ t
        + s * (regP P φp E (P.x0 t + s * ξ) t + QlayP P φm φp Qm Qp E 1 ξ t) := by
  rw [UintFun_expand_right]
  simp only [ubarP, QlayP]
theorem exists_pos_forall_mem_Ioo {p : ℝ → Prop} (h : ∀ᶠ s in 𝓝[>] (0 : ℝ), p s) :
    ∃ δ > 0, ∀ s ∈ Ioo (0 : ℝ) δ, p s := by
  rw [eventually_nhdsWithin_iff] at h
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨ε, hε, fun s hs => hball ?_ hs.1⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hs.1, hs.2]
theorem right_state_mem (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hE : 0 < E) (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ δ > 0, δ ≤ E ∧ ∀ s ∈ Icc (0 : ℝ) δ,
      (P.x0 t + s * ξ, t) ∈ rightClosed P.x0 ∧
      UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
        ∈ Icc P.stateLo P.stateHi := by
  obtain ⟨hlo, hhi⟩ := k1V0_mem_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q t hξ
  set k0 : ℝ := φp (P.x0 t) t + Qp ξ t with hk0
  have hk0def : k0 = φp (P.x0 t) t + Qp ξ t := hk0
  rw [hk0def] at hlo hhi

  have hcont : Tendsto (fun s : ℝ =>
      UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
      (𝓝[>] (0 : ℝ)) (𝓝 k0) := by
    have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hprod : Tendsto (fun s : ℝ => s * (regP P φp E (P.x0 t + s * ξ) t
        + QlayP P φm φp Qm Qp E 1 ξ t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hinner : Tendsto (fun s : ℝ => regP P φp E (P.x0 t + s * ξ) t
          + QlayP P φm φp Qm Qp E 1 ξ t) (𝓝[>] (0 : ℝ))
          (𝓝 (Vp P E φp t + QlayP P φm φp Qm Qp E 1 ξ t)) :=
        (regP_path_tendsto (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t hξ).add
          tendsto_const_nhds
      simpa using hid.mul hinner
    have hsum := ((phiP_path_tendsto (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      i t hξ).add (tendsto_const_nhds : Tendsto (fun _ : ℝ => Qp ξ t) (𝓝[>] (0 : ℝ))
        (𝓝 (Qp ξ t)))).add hprod
    have hsum' : Tendsto (fun s : ℝ => φp (P.x0 t + s * ξ) t + Qp ξ t
        + s * (regP P φp E (P.x0 t + s * ξ) t + QlayP P φm φp Qm Qp E 1 ξ t))
        (𝓝[>] (0 : ℝ)) (𝓝 k0) := by
      simpa only [add_zero, hk0def] using hsum
    refine hsum'.congr' ?_
    filter_upwards with s
    exact (UintFun_actual_expand_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (Qm := Qm) (Qp := Qp) (E := E) i q t s).symm
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
        ∈ Ioo P.stateLo P.stateHi :=
    hcont.eventually (isOpen_Ioo.mem_nhds ⟨hlo, hhi⟩)
  have hx0lt : P.x0 t < 1 := (i.h.geometry.interface_inside t).2
  have hup : ∀ᶠ s in 𝓝[>] (0 : ℝ), s * ξ ≤ 1 - P.x0 t := by
    have hpos : 0 < (1 - P.x0 t) / (2 * ξ) := by positivity
    have hle : Iio ((1 - P.x0 t) / (2 * ξ)) ∈ 𝓝[>] (0 : ℝ) :=
      mem_of_superset (inter_mem_nhdsWithin (Ioi (0:ℝ)) (Iio_mem_nhds hpos))
        (fun s hs => hs.2)
    filter_upwards [hle, self_mem_nhdsWithin] with s hs hs0
    have : s * ξ ≤ ((1 - P.x0 t) / (2 * ξ)) * ξ := by
      exact mul_le_mul_of_nonneg_right hs.le hξ.le
    have hval : ((1 - P.x0 t) / (2 * ξ)) * ξ = (1 - P.x0 t) / 2 := by
      field_simp
    linarith
  obtain ⟨δ, hδpos, hδ⟩ := exists_pos_forall_mem_Ioo (p := fun s =>
    0 < s ∧ s * ξ ≤ 1 - P.x0 t ∧
      UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
        ∈ Ioo P.stateLo P.stateHi)
    ((show ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s from self_mem_nhdsWithin).and (hup.and hev))
  refine ⟨min (δ / 2) E, lt_min (by linarith) hE, min_le_right _ _, ?_⟩
  intro s hs
  have hsδ : s < δ := lt_of_le_of_lt (hs.2.trans (min_le_left _ _)) (by linarith)
  rcases lt_or_eq_of_le hs.1 with hs0 | hs0
  · obtain ⟨-, hup', hmem⟩ := hδ s ⟨hs0, hsδ⟩
    exact ⟨⟨le_of_lt (by nlinarith : P.x0 t < P.x0 t + s * ξ), by linarith⟩,
      ⟨le_of_lt hmem.1, hmem.2.le⟩⟩
  · subst hs0
    rw [show P.x0 t + 0 * ξ = P.x0 t from by ring,
      UintFun_zero_val_right (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (E := E) i q t ξ]
    exact ⟨⟨le_rfl, hx0lt.le⟩, ⟨hlo.le, hhi.le⟩⟩
theorem eventually_side_right (i : Inputs P φm φp p₀ E) (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ P.x0 t + s * ξ ∈ Ioo (P.x0 t) 1 := by
  have hx0lt : P.x0 t < 1 := (i.h.geometry.interface_inside t).2
  have hcont : Continuous (fun s : ℝ => P.x0 t + s * ξ) := by fun_prop
  have hlt : ∀ᶠ s in 𝓝[>] (0 : ℝ), P.x0 t + s * ξ < 1 := by
    have h0 : P.x0 t + 0 * ξ < 1 := by simpa using hx0lt
    exact (hcont.continuousAt.eventually (isOpen_Iio.mem_nhds h0)).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hlt] with s hs hs1
  exact ⟨hs, by have := mul_pos hs hξ; linarith, hs1⟩
end DiplomPhysical.Pullback.A1RightBase
