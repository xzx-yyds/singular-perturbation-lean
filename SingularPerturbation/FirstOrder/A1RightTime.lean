import SingularPerturbation.FirstOrder.A1Fterm2
import SingularPerturbation.FirstOrder.A1RightUxixi
import SingularPerturbation.FirstOrder.R22Both
import SingularPerturbation.FirstOrder.R57Q0MovingPrep

open Set Filter
open Diplom
open scoped Topology ContDiff
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR26
open DiplomPhysical.Pullback.ProtoR52
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.JointCThree
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.HalfLineResponse
open DiplomPhysical.FiniteInterval
open DiplomPhysical.Pullback.ProtoR7
open DiplomPhysical.Pullback.ProtoR7Phys
open DiplomPhysical.Pullback.ProtoR22
open DiplomPhysical.Pullback.ProtoR57
open DiplomPhysical.Pullback.A1RightBase
open DiplomPhysical.Pullback.A1RightUxixi
open DiplomPhysical.Pullback.A1Fterm2
open ParameterDerivativeContract
namespace DiplomPhysical.Pullback.A1RightTime
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem x_limit_right (P : EquationData) (t ξ : ℝ) :
    Tendsto (fun s : ℝ => P.x0 t + s * ξ) (𝓝[>] (0 : ℝ)) (𝓝 (P.x0 t)) := by
  have h : ContinuousAt (fun s : ℝ => P.x0 t + s * ξ) 0 := by fun_prop
  simpa using h.continuousWithinAt (s := Ioi (0 : ℝ)) |>.tendsto
theorem physical_limit_right (i : Inputs P φm φp p₀ E) (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun s : ℝ => (P.x0 t + s * ξ, t)) (𝓝[>] (0 : ℝ))
      (𝓝[rightClosed P.x0] (P.x0 t, t)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨(x_limit_right P t ξ).prodMk_nhds tendsto_const_nhds, ?_⟩
  filter_upwards [eventually_side_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    i t hξ] with s hs
  exact ⟨hs.2.1.le, hs.2.2.le⟩
theorem strip_location_limit_right (i : Inputs P φm φp p₀ E) (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun s : ℝ => (1 + s * ξ / (P.x0 t - 1), t)) (𝓝[>] (0 : ℝ))
      (𝓝[strip] (1, t)) := by
  have h : ContinuousAt (fun s : ℝ => (1 + s * ξ / (P.x0 t - 1), t)) 0 := by fun_prop
  refine tendsto_nhdsWithin_iff.mpr ⟨by
    simpa using (h.continuousWithinAt (s := Ioi (0 : ℝ))).tendsto, ?_⟩
  have hd : P.x0 t - 1 < 0 := by
    have := (i.h.geometry.interface_inside t).2
    linarith
  filter_upwards [eventually_side_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    i t hξ] with s hs
  obtain ⟨hs0, hsx⟩ := hs
  have hsξ : 0 < s * ξ := mul_pos hs0 hξ
  refine ⟨⟨?_, ?_⟩, trivial⟩
  ·
    have h1 : -1 < s * ξ / (P.x0 t - 1) := by
      rw [lt_div_iff_of_neg hd]
      linarith [hsx.2]
    linarith
  ·
    have h2 : s * ξ / (P.x0 t - 1) < 0 := div_neg_of_pos_of_neg hsξ hd
    linarith
theorem outer_path_right (i : Inputs P φm φp p₀ E) {s ξ t : ℝ}
    (hi : P.x0 t + s * ξ ∈ Ioo (P.x0 t) 1) :
    HasDerivAt (fun τ => φp (P.x0 τ + s * ξ) τ)
      (fderivWithin ℝ (Function.uncurry φp) (rightClosed P.x0) (P.x0 t + s * ξ, t)
        (deriv P.x0 t, 1)) t := by
  have hC := right_physical_c3 i.h i.hx i.sAp i.sfp i.hup
  have hN : rightClosed P.x0 ∈ 𝓝 (P.x0 t + s * ξ, t) :=
    right_nhds i.hx.continuous ⟨hi.1, hi.2⟩
  have H := ((hC.differentiableOn (by norm_num) _ (mem_of_mem_nhds hN)).hasFDerivWithinAt).hasFDerivAt hN
  have hX := (i.hx.differentiable (by norm_num : (3 : ℕ∞ω) ≠ 0) t).hasDerivAt
  exact H.comp_hasDerivAt_of_eq t ((hX.add_const (s * ξ)).prodMk (hasDerivAt_id t)) rfl
noncomputable def VRight (P : EquationData) (E : ℝ) (φ : ℝ → ℝ → ℝ) (p : ℝ × ℝ) :=
  variation (fun z => alphaR P E φ z p.2) (fun z => betaR P E φ z p.2) 0 p.1
theorem strip_path_right (i : Inputs P φm φp p₀ E) {s ξ t : ℝ}
    (hs : 0 < s) (hξ : 0 < ξ) (hi : P.x0 t + s * ξ ∈ Ioo (P.x0 t) 1) :
    HasDerivAt (fun τ => regP P φp E (P.x0 τ + s * ξ) τ)
      (fderivWithin ℝ (VRight P E φp) strip (1 + s * ξ / (P.x0 t - 1), t)
        (-(s * ξ) * deriv P.x0 t / (P.x0 t - 1) ^ 2, 1)) t := by
  have hC : ContDiffOn ℝ 1 (VRight P E φp) strip :=
    variation_c1 0 (right_alpha_beta_c1 i).1 (right_alpha_beta_c1 i).2
  have hd (τ : ℝ) : P.x0 τ - 1 < 0 := by
    have := (i.h.geometry.interface_inside τ).2
    linarith
  have hsξ : 0 < s * ξ := mul_pos hs hξ
  have hh : 0 < 1 + s * ξ / (P.x0 t - 1) ∧ 1 + s * ξ / (P.x0 t - 1) < 1 := by
    constructor
    · have h1 : -1 < s * ξ / (P.x0 t - 1) := by
        rw [lt_div_iff_of_neg (hd t)]
        linarith [hi.2]
      linarith
    · have h2 : s * ξ / (P.x0 t - 1) < 0 := div_neg_of_pos_of_neg hsξ (hd t)
      linarith
  have hN : strip ∈ 𝓝 (1 + s * ξ / (P.x0 t - 1), t) :=
    prod_mem_nhds (Icc_mem_nhds hh.1 hh.2) univ_mem
  have H := ((hC.differentiableOn one_ne_zero _ (mem_of_mem_nhds hN)).hasFDerivWithinAt).hasFDerivAt hN
  have hX := (i.hx.differentiable (by norm_num : (3 : ℕ∞ω) ≠ 0) t).hasDerivAt
  have hz : HasDerivAt (fun τ => 1 + s * ξ / (P.x0 τ - 1))
      (-(s * ξ) * deriv P.x0 t / (P.x0 t - 1) ^ 2) t := by
    convert! (((hasDerivAt_const t (s * ξ)).div (hX.sub_const 1) (ne_of_lt (hd t))).const_add 1) using 1
    ring
  have H' := H.comp_hasDerivAt_of_eq (l := VRight P E φp) t (hz.prodMk (hasDerivAt_id t)) rfl
  refine H'.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)
  change regP P φp E (P.x0 τ + s * ξ) τ = VRight P E φp (1 + s * ξ / (P.x0 τ - 1), τ)
  rw [regP_eq_regSolP, regSolP_eq_variation]
  unfold VRight
  congr 1
  field_simp [(ne_of_lt (hd τ))]
  ring
theorem outer_deriv_limit_right (i : Inputs P φm φp p₀ E) (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun s : ℝ => deriv (fun τ => φp (P.x0 τ + s * ξ) τ) t) (𝓝[>] (0 : ℝ))
      (𝓝 (fderivWithin ℝ (Function.uncurry φp) (rightClosed P.x0) (P.x0 t, t)
        (deriv P.x0 t, 1))) := by
  have h3 := right_physical_c3 i.h i.hx i.sAp i.sfp i.hup
  have hu := uniqueDiff_right i.h.geometry (i.hx.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3))
  have hD := (direction_smooth (n := 2) hu h3 (deriv P.x0 t, 1)).continuousOn
  have hp : (P.x0 t, t) ∈ rightClosed P.x0 :=
    ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩
  have h := (hD _ hp).tendsto.comp (physical_limit_right (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) i t hξ)
  apply h.congr'
  filter_upwards [eventually_side_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    i t hξ] with s hs
  exact (outer_path_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i hs.2).deriv.symm
theorem strip_deriv_limit_right (i : Inputs P φm φp p₀ E) (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun s : ℝ => deriv (fun τ => regP P φp E (P.x0 τ + s * ξ) τ) t) (𝓝[>] (0 : ℝ))
      (𝓝 (fderivWithin ℝ (VRight P E φp) strip (1, t) (0, 1))) := by
  have hC : ContDiffOn ℝ 1 (VRight P E φp) strip :=
    variation_c1 0 (right_alpha_beta_c1 i).1 (right_alpha_beta_c1 i).2
  have hu : UniqueDiffOn ℝ strip := uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ
  have hf : ContDiffOn ℝ 0 (fun p => fderivWithin ℝ (VRight P E φp) strip p) strip :=
    hC.fderivWithin hu (by norm_num)
  have hp : ((1 : ℝ), t) ∈ strip := ⟨⟨zero_le_one, le_rfl⟩, trivial⟩
  have H := (hf.continuousOn _ hp).tendsto.comp (strip_location_limit_right (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i t hξ)
  have hvel : ContinuousAt (fun s : ℝ => (-(s * ξ) * deriv P.x0 t / (P.x0 t - 1) ^ 2, (1 : ℝ))) 0 := by
    fun_prop
  have hv : Tendsto (fun s : ℝ => (-(s * ξ) * deriv P.x0 t / (P.x0 t - 1) ^ 2, (1 : ℝ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (0, 1)) := by
    simpa using (hvel.continuousWithinAt (s := Ioi 0)).tendsto
  have hc : Continuous (fun p : ((ℝ × ℝ) →L[ℝ] ℝ) × (ℝ × ℝ) => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have h := hc.continuousAt.tendsto.comp (H.prodMk_nhds hv)
  apply h.congr'
  filter_upwards [eventually_side_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    i t hξ] with s hs
  exact (strip_path_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i hs.1 hξ hs.2).deriv.symm
theorem Ut2_right_limit (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun s : ℝ => Ut2 (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
      (𝓝[>] (0 : ℝ))
      (𝓝 (fderivWithin ℝ (Function.uncurry φp) (rightClosed P.x0) (P.x0 t, t)
        (deriv P.x0 t, 1) + deriv (Qp ξ) t)) := by
  have hQ0 : HasDerivAt (fun τ => Qp ξ τ) (deriv (Qp ξ) t) t :=
    Q0_fixed_time_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
      (E := E) i q hξ.le t
  obtain ⟨_, _, _, _, hq1⟩ := a1_half_axes_prototype (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q
  obtain ⟨d1, h1, _⟩ := (hq1 t).2 ξ hξ.le
  have h1' : HasDerivAt (fun τ => QlayP P φm φp Qm Qp E 1 ξ τ) d1 t := h1
  have hS : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hT := ((outer_deriv_limit_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    i t hξ).add_const (deriv (Qp ξ) t)).add
    (hS.mul ((strip_deriv_limit_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      i t hξ).add_const d1))
  simp only [zero_mul, add_zero] at hT
  apply hT.congr'
  filter_upwards [eventually_side_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    i t hξ] with s hs
  obtain ⟨hs0, hx⟩ := hs
  have ho := (outer_path_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i hx).differentiableAt.hasDerivAt
  have hr := (strip_path_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i hs0 hξ hx).differentiableAt.hasDerivAt
  have H := (ho.add hQ0).add ((hr.add h1').const_mul s)
  symm
  unfold Ut2
  have he : (fun τ => UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ τ s)
      = (fun τ => (φp (P.x0 τ + s * ξ) τ + Qp ξ τ)
          + s * (regP P φp E (P.x0 τ + s * ξ) τ + QlayP P φm φp Qm Qp E 1 ξ τ)) := by
    funext τ
    rw [UintFun_actual_expand_right (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (E := E) i q τ s]
  rw [he]
  exact H.deriv
theorem sUt2_right_tendsto_zero (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun s : ℝ => s * Ut2 (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hS : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  simpa only [zero_mul] using hS.mul (Ut2_right_limit (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q t hξ)
theorem sqUt2_right_zero (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E ξ t : ℝ) :
    (0 : ℝ) ^ 2 * Ut2 (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t 0 = 0 := by simp
theorem sqUt2_right_closed (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) (δ : ℝ) :
    HasDerivWithinAt (fun s : ℝ => s ^ 2 * Ut2 (ubarP P φp E) (QlayP P φm φp Qm Qp E)
      1 P.x0 ξ t s) 0 (Icc 0 δ) 0 := by
  let T := Ut2 (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t
  have h : ContinuousWithinAt (fun s : ℝ => s * T s) (Ioi 0) 0 := by
    change Tendsto _ (𝓝[>] 0) (𝓝 (0 * T 0))
    rw [zero_mul]
    exact sUt2_right_tendsto_zero (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
      (Qp := Qp) (E := E) i q t hξ
  have hc : ContinuousWithinAt (fun s : ℝ => s * T s) (Icc 0 δ) 0 := h.insert.mono (by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with he | hlt
    · exact Or.inl he.symm
    · exact Or.inr hlt)
  simpa only [pow_two, mul_assoc, zero_mul, T] using
    A1Fterm2.hasDerivWithinAt_mul_of_continuousWithinAt hc
theorem common_window_right_time (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hE : 0 < E) (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ δ > 0, δ ≤ E ∧
      (∀ s ∈ Icc (0 : ℝ) δ, (P.x0 t + s * ξ, t) ∈ rightClosed P.x0 ∧
        UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
          ∈ Icc P.stateLo P.stateHi) ∧
      HasDerivWithinAt
        (Uxi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t)
        (slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t
          + deriv (fun z : ℝ => QlayP P φm φp Qm Qp E 1 z t) ξ)
        (Icc (0 : ℝ) δ) 0 ∧
      HasDerivWithinAt
        (Uxixi (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t)
        (deriv (fun z => deriv (fun z' => QlayP P φm φp Qm Qp E 1 z' t) z) ξ)
        (Icc (0 : ℝ) δ) 0 ∧
      HasDerivWithinAt (fun s : ℝ => s ^ 2 * Ut2 (ubarP P φp E)
        (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s) 0 (Icc (0 : ℝ) δ) 0 := by
  obtain ⟨δ, hδ, hδE, hrange, h1, h2⟩ := common_window_right (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hE t hξ
  exact ⟨δ, hδ, hδE, hrange, h1, h2, sqUt2_right_closed (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q t hξ δ⟩
end DiplomPhysical.Pullback.A1RightTime
