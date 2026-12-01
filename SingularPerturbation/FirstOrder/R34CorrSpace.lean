import SingularPerturbation.FirstOrder.R33CorrTime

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
open DiplomPhysical.Pullback.ProtoR33
namespace DiplomPhysical.Pullback.ProtoR34
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem jumpKiller_second_abs_le {ξ : ℝ} (hξ : 0 ≤ ξ) :
    |(1 ^ 2 * ξ - 2 * 1) * Real.exp (-1 * ξ)| ≤ 2 := by
  have h1 : -1 * ξ = -ξ := by ring
  have h2 : (1 : ℝ) ^ 2 * ξ - 2 * 1 = ξ - 2 := by ring
  rw [h1, h2, abs_mul, abs_of_pos (Real.exp_pos (-ξ))]
  by_cases hc : ξ ≤ 2
  · have hcoef : |ξ - 2| ≤ 2 := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    calc |ξ - 2| * Real.exp (-ξ) ≤ 2 * 1 := by
          refine mul_le_mul hcoef ?_ (Real.exp_pos _).le (by norm_num)
          rw [Real.exp_le_one_iff]
          linarith
      _ = 2 := by ring
  · have hcoef : |ξ - 2| = ξ - 2 := abs_of_nonneg (by linarith)
    rw [hcoef]
    calc (ξ - 2) * Real.exp (-ξ) ≤ ξ * Real.exp (-ξ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ ≤ 1 := mul_exp_neg_le_one hξ
      _ ≤ 2 := by norm_num
theorem corrTerm_hasDerivAt_x_left (_i : Inputs P φm φp p₀ E) (_q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (_hε : 0 < ε) {x t : ℝ} (hx : x < P.x0 t) :
    HasDerivAt (fun u => corrTerm P φm φp Qm Qp E ε u t) 0 x := by
  have hnb : ∀ᶠ u in 𝓝 x, u < P.x0 t := Iio_mem_nhds hx
  have hev : (fun u => corrTerm P φm φp Qm Qp E ε u t) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [hnb] with u hu
    simp only [corrTerm, show ¬ (P.x0 t ≤ u) from not_le.mpr hu, ite_false]
  exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
theorem corrTerm_hasDerivAt_x2_left (_i : Inputs P φm φp p₀ E) (_q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (_hε : 0 < ε) {x t : ℝ} (hx : x < P.x0 t) :
    HasDerivAt (fun u => deriv (fun v => corrTerm P φm φp Qm Qp E ε v t) u) 0 x := by
  have hnb : ∀ᶠ u in 𝓝 x, u < P.x0 t := Iio_mem_nhds hx
  have hfun : (fun u => deriv (fun v => corrTerm P φm φp Qm Qp E ε v t) u) =ᶠ[𝓝 x]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [hnb] with u hu
    have h0 : (fun v => corrTerm P φm φp Qm Qp E ε v t) =ᶠ[𝓝 u] (fun _ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hu] with v hv
      simp only [corrTerm, show ¬ (P.x0 t ≤ v) from not_le.mpr hv, ite_false]
    rw [h0.deriv_eq]
    simp only [deriv_const]
  exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hfun
set_option maxHeartbeats 8000000 in
theorem corrTerm_hasDerivAt_x_right (_i : Inputs P φm φp p₀ E) (_q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : P.x0 t < x) :
    HasDerivAt (fun u => corrTerm P φm φp Qm Qp E ε u t)
      (-(Jc P φm φp Qm Qp E ε t
        * ((1 - 1 * ((x - P.x0 t) / ε)) * Real.exp (-1 * ((x - P.x0 t) / ε))))) x := by
  have hnb : ∀ᶠ u in 𝓝 x, P.x0 t < u := Ioi_mem_nhds hx
  have hev : (fun u => corrTerm P φm φp Qm Qp E ε u t) =ᶠ[𝓝 x]
      (fun u => -(ε * Jc P φm φp Qm Qp E ε t * jumpKiller 1 ((u - P.x0 t) / ε))) := by
    filter_upwards [hnb] with u hu
    simp only [corrTerm, show P.x0 t ≤ u from le_of_lt hu, ite_true]
  have hξ : HasDerivAt (fun u => (u - P.x0 t) / ε) (1 / ε) x :=
    ((hasDerivAt_id x).sub_const (P.x0 t)).div_const ε
  have hψ : HasDerivAt ((fun ξ => jumpKiller 1 ξ) ∘ fun u => (u - P.x0 t) / ε)
      (((1 - 1 * ((x - P.x0 t) / ε)) * Real.exp (-1 * ((x - P.x0 t) / ε))) * (1 / ε)) x :=
    HasDerivAt.comp x (jumpKiller_hasDerivAt 1 ((x - P.x0 t) / ε)) hξ
  have hmain : HasDerivAt (fun u => (-(ε * Jc P φm φp Qm Qp E ε t)) * jumpKiller 1 ((u - P.x0 t) / ε))
      (-(Jc P φm φp Qm Qp E ε t
        * ((1 - 1 * ((x - P.x0 t) / ε)) * Real.exp (-1 * ((x - P.x0 t) / ε))))) x := by
    have h := (by simpa only [Function.comp_def] using hψ :
      HasDerivAt (fun u => jumpKiller 1 ((u - P.x0 t) / ε))
        (((1 - 1 * ((x - P.x0 t) / ε)) * Real.exp (-1 * ((x - P.x0 t) / ε))) * (1 / ε)) x).const_mul
      (-(ε * Jc P φm φp Qm Qp E ε t))
    have hv : (-(ε * Jc P φm φp Qm Qp E ε t))
        * (((1 - 1 * ((x - P.x0 t) / ε)) * Real.exp (-1 * ((x - P.x0 t) / ε))) * (1 / ε))
        = -(Jc P φm φp Qm Qp E ε t
          * ((1 - 1 * ((x - P.x0 t) / ε)) * Real.exp (-1 * ((x - P.x0 t) / ε)))) := by
      have h1 : ε * (1 / ε) = 1 := by field_simp
      calc (-(ε * Jc P φm φp Qm Qp E ε t))
            * (((1 - 1 * ((x - P.x0 t) / ε)) * Real.exp (-1 * ((x - P.x0 t) / ε))) * (1 / ε))
          = -(Jc P φm φp Qm Qp E ε t * (ε * (1 / ε))
              * ((1 - 1 * ((x - P.x0 t) / ε)) * Real.exp (-1 * ((x - P.x0 t) / ε)))) := by ring
        _ = -(Jc P φm φp Qm Qp E ε t
              * ((1 - 1 * ((x - P.x0 t) / ε)) * Real.exp (-1 * ((x - P.x0 t) / ε)))) := by
            rw [h1]; ring
    convert h using 1
    exact hv.symm
  exact (Filter.EventuallyEq.hasDerivAt_iff hev).mpr (by simpa only [neg_mul] using hmain)
set_option maxHeartbeats 8000000 in
theorem corrTerm_hasDerivAt_x2_right (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : P.x0 t < x) :
    HasDerivAt (fun u => deriv (fun v => corrTerm P φm φp Qm Qp E ε v t) u)
      (-(Jc P φm φp Qm Qp E ε t / ε)
        * ((1 ^ 2 * ((x - P.x0 t) / ε) - 2 * 1) * Real.exp (-1 * ((x - P.x0 t) / ε)))) x := by
  have hnb : ∀ᶠ u in 𝓝 x, P.x0 t < u := Ioi_mem_nhds hx
  have hev : (fun u => deriv (fun v => corrTerm P φm φp Qm Qp E ε v t) u) =ᶠ[𝓝 x]
      (fun u => -(Jc P φm φp Qm Qp E ε t
        * ((1 - 1 * ((u - P.x0 t) / ε)) * Real.exp (-1 * ((u - P.x0 t) / ε))))) := by
    filter_upwards [hnb] with u hu
    exact (corrTerm_hasDerivAt_x_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
      (Qp := Qp) (E := E) i q hε hu).deriv
  have hξ : HasDerivAt (fun u => (u - P.x0 t) / ε) (1 / ε) x :=
    ((hasDerivAt_id x).sub_const (P.x0 t)).div_const ε
  have hψ : HasDerivAt ((fun ξ => (1 - 1 * ξ) * Real.exp (-1 * ξ)) ∘ fun u => (u - P.x0 t) / ε)
      (((1 ^ 2 * ((x - P.x0 t) / ε) - 2 * 1) * Real.exp (-1 * ((x - P.x0 t) / ε))) * (1 / ε)) x :=
    HasDerivAt.comp x (jumpKiller_second_deriv 1 ((x - P.x0 t) / ε)) hξ
  have hmain : HasDerivAt
      (fun u => (-(Jc P φm φp Qm Qp E ε t))
        * ((1 - 1 * ((u - P.x0 t) / ε)) * Real.exp (-1 * ((u - P.x0 t) / ε))))
      (-(Jc P φm φp Qm Qp E ε t / ε)
        * ((1 ^ 2 * ((x - P.x0 t) / ε) - 2 * 1) * Real.exp (-1 * ((x - P.x0 t) / ε)))) x := by
    have h := (by simpa only [Function.comp_def] using hψ :
      HasDerivAt (fun u => (1 - 1 * ((u - P.x0 t) / ε)) * Real.exp (-1 * ((u - P.x0 t) / ε)))
        (((1 ^ 2 * ((x - P.x0 t) / ε) - 2 * 1) * Real.exp (-1 * ((x - P.x0 t) / ε))) * (1 / ε)) x).const_mul
      (-(Jc P φm φp Qm Qp E ε t))
    have hv : (-(Jc P φm φp Qm Qp E ε t))
        * (((1 ^ 2 * ((x - P.x0 t) / ε) - 2 * 1) * Real.exp (-1 * ((x - P.x0 t) / ε))) * (1 / ε))
        = -(Jc P φm φp Qm Qp E ε t / ε)
          * ((1 ^ 2 * ((x - P.x0 t) / ε) - 2 * 1) * Real.exp (-1 * ((x - P.x0 t) / ε))) := by
      rw [div_eq_mul_inv]
      ring
    convert h using 1
    exact hv.symm
  exact (Filter.EventuallyEq.hasDerivAt_iff hev).mpr (by simpa only [neg_mul] using hmain)
set_option maxHeartbeats 8000000 in
theorem corrTerm_x_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C > 0, ∀ ε : ℝ, 0 < ε → ∀ x t, P.x0 t < x →
      |deriv (fun u => corrTerm P φm φp Qm Qp E ε u t) x| ≤ C * ε := by
  obtain ⟨B, hB, hb⟩ := jump_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q
  refine ⟨B + 1, by linarith, fun ε hε x t hx => ?_⟩
  have hder := (corrTerm_hasDerivAt_x_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q hε hx).deriv
  rw [hder, abs_neg, abs_mul]
  have hξ : 0 ≤ (x - P.x0 t) / ε := div_nonneg (by linarith [hx]) hε.le
  have hψ' : |(1 - 1 * ((x - P.x0 t) / ε)) * Real.exp (-1 * ((x - P.x0 t) / ε))| ≤ 1 :=
    jumpKiller_deriv_abs_le_one hξ
  have hJ : |Jc P φm φp Qm Qp E ε t| ≤ B * ε := hb ε hε t
  calc |Jc P φm φp Qm Qp E ε t|
        * |(1 - 1 * ((x - P.x0 t) / ε)) * Real.exp (-1 * ((x - P.x0 t) / ε))|
      ≤ (B * ε) * 1 := by
        refine mul_le_mul hJ hψ' (abs_nonneg _) (by positivity)
    _ ≤ (B + 1) * ε := by nlinarith [hε.le, hB.le]
set_option maxHeartbeats 8000000 in
theorem corrTerm_x2_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C > 0, ∀ ε : ℝ, 0 < ε → ∀ x t, P.x0 t < x →
      |deriv (fun u => deriv (fun v => corrTerm P φm φp Qm Qp E ε v t) u) x| ≤ C := by
  obtain ⟨B, hB, hb⟩ := jump_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q
  refine ⟨2 * B + 1, by linarith, fun ε hε x t hx => ?_⟩
  have hder := (corrTerm_hasDerivAt_x2_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q hε hx).deriv
  rw [hder, abs_mul, abs_neg]
  have hξ : 0 ≤ (x - P.x0 t) / ε := div_nonneg (by linarith [hx]) hε.le
  have hψ'' : |(1 ^ 2 * ((x - P.x0 t) / ε) - 2 * 1) * Real.exp (-1 * ((x - P.x0 t) / ε))| ≤ 2 :=
    jumpKiller_second_abs_le hξ
  have hJ : |Jc P φm φp Qm Qp E ε t| ≤ B * ε := hb ε hε t
  have hJε : |Jc P φm φp Qm Qp E ε t / ε| ≤ B := by
    rw [abs_div, abs_of_pos hε]
    rw [div_le_iff₀ hε]
    have h2 : B * ε = B * ε := rfl
    nlinarith [hJ, hε.le]
  calc |Jc P φm φp Qm Qp E ε t / ε|
        * |(1 ^ 2 * ((x - P.x0 t) / ε) - 2 * 1) * Real.exp (-1 * ((x - P.x0 t) / ε))|
      ≤ B * 2 := by
        refine mul_le_mul hJε hψ'' (abs_nonneg _) hB.le
    _ ≤ 2 * B + 1 := by linarith
end DiplomPhysical.Pullback.ProtoR34
