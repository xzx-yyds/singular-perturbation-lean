import SingularPerturbation.FirstOrder.R32Slopes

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
namespace DiplomPhysical.Pullback.ProtoR33
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def corrTerm (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E : ℝ) (ε : ℝ)
    (x t : ℝ) : ℝ :=
  if P.x0 t ≤ x then -(ε * Jc P φm φp Qm Qp E ε t * jumpKiller 1 ((x - P.x0 t) / ε)) else 0
theorem Un2corr_eq (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E : ℝ) (ε x t : ℝ) :
    Un2corr P φm φp Qm Qp E ε x t
      = Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
          (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
        + corrTerm P φm φp Qm Qp E ε x t := rfl
theorem jumpKiller_deriv_abs_le_one {ξ : ℝ} (hξ : 0 ≤ ξ) :
    |(1 - 1 * ξ) * Real.exp (-1 * ξ)| ≤ 1 := by
  have h1 : -1 * ξ = -ξ := by ring
  have hc : (1 : ℝ) - 1 * ξ = 1 - ξ := by ring
  rw [h1, hc, abs_mul]
  have hexp : |Real.exp (-ξ)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    linarith
  by_cases hc : ξ ≤ 1
  · have hcoef : |1 - ξ| ≤ 1 := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    calc |1 - ξ| * |Real.exp (-ξ)| ≤ 1 * 1 :=
          mul_le_mul hcoef hexp (abs_nonneg _) (by norm_num)
      _ = 1 := by ring
  · have hcoef : |1 - ξ| ≤ ξ := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    calc |1 - ξ| * |Real.exp (-ξ)| ≤ ξ * |Real.exp (-ξ)| :=
          mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
      _ = |ξ * Real.exp (-ξ)| := by rw [abs_mul, abs_of_nonneg hξ]
      _ ≤ 1 := by
          have h := jumpKiller_abs_le_one hξ
          have h2 : -1 * ξ = -ξ := by ring
          simpa only [jumpKiller, h2] using h
theorem x0_deriv_bound (i : Inputs P φm φp p₀ E) :
    ∃ M > 0, ∀ t, |deriv P.x0 t| ≤ M := by
  have hc : Continuous (deriv P.x0) :=
    i.hx.continuous_deriv (by norm_num : (1 : ℕ∞ω) ≤ 3)
  have hp : Function.Periodic (deriv P.x0) P.T :=
    period_deriv i.h.geometry.interface_periodic
  obtain ⟨M, hM, hb⟩ := bounded_phase i.h.geometry.period_pos hc hp
  exact ⟨M + 1, by linarith, fun t => (hb t).trans (le_add_of_nonneg_right zero_le_one)⟩
set_option maxHeartbeats 8000000 in
theorem corrTerm_hasDerivAt_left (i : Inputs P φm φp p₀ E) (_q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (_hε : 0 < ε) {x t : ℝ} (hx : x < P.x0 t) :
    HasDerivAt (fun s => corrTerm P φm φp Qm Qp E ε x s) 0 t := by
  have hcont : ∀ᶠ s in 𝓝 t, x < P.x0 s :=
    i.h.geometry.interface_continuous.continuousAt.eventually (isOpen_Ioi.mem_nhds hx)
  have hev : (fun s => corrTerm P φm φp Qm Qp E ε x s) =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
    filter_upwards [hcont] with s hs
    simp only [corrTerm, show ¬ (P.x0 s ≤ x) from not_le.mpr hs, ite_false]
  exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
set_option maxHeartbeats 8000000 in
theorem corrTerm_hasDerivAt_right (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : P.x0 t < x) :
    HasDerivAt (fun s => corrTerm P φm φp Qm Qp E ε x s)
      (-(ε * deriv (Jc P φm φp Qm Qp E ε) t * jumpKiller 1 ((x - P.x0 t) / ε))
        + Jc P φm φp Qm Qp E ε t * deriv P.x0 t
            * ((1 - 1 * ((x - P.x0 t) / ε)) * Real.exp (-1 * ((x - P.x0 t) / ε)))) t := by
  have hcont : ∀ᶠ s in 𝓝 t, P.x0 s < x :=
    i.h.geometry.interface_continuous.continuousAt.eventually (isOpen_Iio.mem_nhds hx)
  have hev : (fun s => corrTerm P φm φp Qm Qp E ε x s)
      =ᶠ[𝓝 t] (fun s => -(ε * Jc P φm φp Qm Qp E ε s * jumpKiller 1 ((x - P.x0 s) / ε))) := by
    filter_upwards [hcont] with s hs
    simp only [corrTerm, show P.x0 s ≤ x from le_of_lt hs, ite_true]
  have hLne : ε ≠ 0 := ne_of_gt hε
  have hJ : HasDerivAt (fun s => Jc P φm φp Qm Qp E ε s) (deriv (Jc P φm φp Qm Qp E ε) t) t := by
    have h := Jc_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
      (E := E) i q hε t
    rw [h.deriv]
    exact h
  have hx0 : HasDerivAt (fun s => P.x0 s) (deriv P.x0 t) t :=
    (i.hx.differentiable (by norm_num : (3 : ℕ∞ω) ≠ 0) t).hasDerivAt
  have hξ : HasDerivAt (fun s => (x - P.x0 s) / ε) (-(deriv P.x0 t) / ε) t := by
    have h := (hx0.const_sub x).div_const ε
    simpa only using h
  have hψ : HasDerivAt ((fun ξ => jumpKiller 1 ξ) ∘ fun s => (x - P.x0 s) / ε)
      (((1 - 1 * ((x - P.x0 t) / ε)) * Real.exp (-1 * ((x - P.x0 t) / ε)))
        * (-(deriv P.x0 t) / ε)) t :=
    HasDerivAt.comp t (jumpKiller_hasDerivAt 1 ((x - P.x0 t) / ε)) hξ
  have hprod := (hJ.mul (by simpa only [Function.comp_def] using hψ : HasDerivAt (fun s => jumpKiller 1 ((x - P.x0 s) / ε)) (((1 - 1 * ((x - P.x0 t) / ε)) * Real.exp (-1 * ((x - P.x0 t) / ε))) * (-(deriv P.x0 t) / ε)) t)).const_mul (-ε)
  have hfun : (fun s => -(ε * Jc P φm φp Qm Qp E ε s * jumpKiller 1 ((x - P.x0 s) / ε)))
      = fun s => (-ε) * (Jc P φm φp Qm Qp E ε s * jumpKiller 1 ((x - P.x0 s) / ε)) := by
    funext s; ring
  have hmain : HasDerivAt
      (fun s => -(ε * Jc P φm φp Qm Qp E ε s * jumpKiller 1 ((x - P.x0 s) / ε)))
      (-(ε * deriv (Jc P φm φp Qm Qp E ε) t * jumpKiller 1 ((x - P.x0 t) / ε))
        + Jc P φm φp Qm Qp E ε t * deriv P.x0 t
            * ((1 - 1 * ((x - P.x0 t) / ε)) * Real.exp (-1 * ((x - P.x0 t) / ε)))) t := by
    rw [hfun]
    convert hprod using 1
    field_simp
    ring
  exact (Filter.EventuallyEq.hasDerivAt_iff hev).mpr (by simpa only [Function.comp_def] using hmain)
set_option maxHeartbeats 8000000 in
theorem corrTerm_time_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ x t, P.x0 t < x →
      |deriv (fun s => corrTerm P φm φp Qm Qp E ε x s) t| ≤ C * ε := by
  obtain ⟨B, hB, hb⟩ := jump_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q
  obtain ⟨C1, hC1, hc1⟩ := Jc_deriv_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q
  obtain ⟨M, hM, hm⟩ := x0_deriv_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  refine ⟨C1 + B * M + 1, by positivity, fun ε hε hε1 x t hx => ?_⟩
  have hder := (corrTerm_hasDerivAt_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q hε hx).deriv
  rw [hder]
  have hξ : 0 ≤ (x - P.x0 t) / ε := div_nonneg (by linarith [hx]) hε.le
  have hψ : |jumpKiller 1 ((x - P.x0 t) / ε)| ≤ 1 := jumpKiller_abs_le_one hξ
  have hψ' : |(1 - 1 * ((x - P.x0 t) / ε)) * Real.exp (-1 * ((x - P.x0 t) / ε))| ≤ 1 :=
    jumpKiller_deriv_abs_le_one hξ
  have hJt : |deriv (Jc P φm φp Qm Qp E ε) t| ≤ C1 * ε := hc1 ε hε t
  have hJ : |Jc P φm φp Qm Qp E ε t| ≤ B * ε := hb ε hε t
  have hx0 : |deriv P.x0 t| ≤ M := hm t
  have h1 : |-(ε * deriv (Jc P φm φp Qm Qp E ε) t * jumpKiller 1 ((x - P.x0 t) / ε))|
      ≤ C1 * ε ^ 2 := by
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos hε]
    calc ε * |deriv (Jc P φm φp Qm Qp E ε) t| * |jumpKiller 1 ((x - P.x0 t) / ε)|
        ≤ ε * (C1 * ε) * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hJt hε.le) hψ (abs_nonneg _) ?_
          positivity
      _ = C1 * ε ^ 2 := by ring
  have h2 : |Jc P φm φp Qm Qp E ε t * deriv P.x0 t
        * ((1 - 1 * ((x - P.x0 t) / ε)) * Real.exp (-1 * ((x - P.x0 t) / ε)))|
      ≤ B * ε * M := by
    rw [abs_mul, abs_mul]
    calc |Jc P φm φp Qm Qp E ε t| * |deriv P.x0 t|
          * |(1 - 1 * ((x - P.x0 t) / ε)) * Real.exp (-1 * ((x - P.x0 t) / ε))|
        ≤ (B * ε) * M * 1 := by
          refine mul_le_mul (mul_le_mul hJ hx0 (abs_nonneg _) (by positivity)) hψ'
            (abs_nonneg _) (by positivity)
      _ = B * ε * M := by ring
  calc |-(ε * deriv (Jc P φm φp Qm Qp E ε) t * jumpKiller 1 ((x - P.x0 t) / ε))
        + Jc P φm φp Qm Qp E ε t * deriv P.x0 t
            * ((1 - 1 * ((x - P.x0 t) / ε)) * Real.exp (-1 * ((x - P.x0 t) / ε)))|
      ≤ C1 * ε ^ 2 + B * ε * M :=
        (abs_add_le _ _).trans (add_le_add h1 h2)
    _ ≤ (C1 + B * M + 1) * ε := by
        have hε2 : ε ^ 2 ≤ ε := by nlinarith [hε.le, hε1]
        nlinarith [hε.le, hε2, hB.le, hM.le, hC1.le]
end DiplomPhysical.Pullback.ProtoR33
