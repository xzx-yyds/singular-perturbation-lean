import SingularPerturbation.SecondOrder.Rev128SecQ1BarPolyTaylor

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularSideSolver DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.SideJets ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
theorem exists_box_fderiv_bound {P : EquationData} {E : ℝ} {side : Side} {t : ℝ}
    {F : ((ℝ × ℝ) × ℝ) → ℝ}
    (hF : ContDiffOn ℝ 1 F (boxT P E side t))
    (hK : UniqueDiffOn ℝ (boxT P E side t)) (hKc : IsCompact (boxT P E side t)) :
    ∃ C : ℝ, ∀ z ∈ boxT P E side t, ‖fderivWithin ℝ F (boxT P E side t) z‖ ≤ C := by
  have hcont : ContinuousOn (fun z => fderivWithin ℝ F (boxT P E side t) z)
      (boxT P E side t) := by
    exact (hF.fderivWithin hK (m := 0) (by norm_num)).continuousOn
  exact hKc.exists_bound_of_continuousOn hcont
theorem boxPath_sub_norm {V U X : ℝ → ℝ} (s : ℝ) :
    ‖boxPath V X s - boxPath U X s‖ = |V s - U s| := by
  simp [boxPath, Prod.norm_def, Real.norm_eq_abs]
theorem boxPath_peano_transfer {P : EquationData} {E : ℝ} {side : Side} {t : ℝ}
    {F : ((ℝ × ℝ) × ℝ) → ℝ} {V : ℝ → ℝ} {u₀ x₀ B M N ξ : ℝ}
    (hF : ContDiffOn ℝ 4 F (boxT P E side t))
    (hK : UniqueDiffOn ℝ (boxT P E side t))
    (hKconv : Convex ℝ (boxT P E side t)) (hKc : IsCompact (boxT P E side t))
    (h0 : boxPath (polyV u₀ B M N) (polyX x₀ ξ) 0 ∈ boxT P E side t)
    (hpoly : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      boxPath (polyV u₀ B M N) (polyX x₀ ξ) s ∈ boxT P E side t)
    (hVbox : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      boxPath V (polyX x₀ ξ) s ∈ boxT P E side t)
    (hV : Tendsto (fun s => (V s - polyV u₀ B M N s) / s ^ 3)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun s => (F (boxPath V (polyX x₀ ξ) s) -
      (F (boxPath (polyV u₀ B M N) (polyX x₀ ξ) 0) +
        s * pathJet1 (boxT P E side t) B ξ F (boxPath (polyV u₀ B M N) (polyX x₀ ξ) 0) +
        s ^ 2 / 2 * pathJet2 (boxT P E side t) B (2 * M) ξ 0 F
          (boxPath (polyV u₀ B M N) (polyX x₀ ξ) 0) +
        s ^ 3 / 6 * pathJet3 (boxT P E side t) B (2 * M) (6 * N) ξ 0 0 F
          (boxPath (polyV u₀ B M N) (polyX x₀ ξ) 0))) / s ^ 3)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let U := polyV u₀ B M N
  let X := polyX x₀ ξ
  obtain ⟨C, hC⟩ := exists_box_fderiv_bound (hF.of_le (by norm_num)) hK hKc
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC _ h0)
  have hLip : Tendsto (fun s => (F (boxPath V X s) - F (boxPath U X s)) / s ^ 3)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hlim : Tendsto (fun s => C * |(V s - U s) / s ^ 3|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := hV.abs.const_mul C
      simpa using h
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    refine squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) ?_ hlim
    filter_upwards [hVbox, hpoly, self_mem_nhdsWithin] with s hVs hUs hsp
    have hsp' : 0 < s := hsp
    have hnorm : ‖boxPath U X s - boxPath V X s‖ = |V s - U s| := by
      rw [boxPath_sub_norm]
      exact abs_sub_comm _ _
    have hF1 : ContDiffOn ℝ 1 F (boxT P E side t) := hF.of_le (by norm_num)
    have hmean := hKconv.norm_image_sub_le_of_norm_fderivWithin_le
      (hF1.differentiableOn (by norm_num)) hC hVs hUs
    rw [Real.norm_eq_abs, hnorm] at hmean
    simp only [abs_div, abs_of_pos (pow_pos hsp' 3)]
    rw [abs_sub_comm] at hmean
    have hstep : |F (boxPath V X s) - F (boxPath U X s)| ≤ C * |V s - U s| := by
      simpa only [U, X] using hmean
    calc |F (boxPath V X s) - F (boxPath U X s)| / s ^ 3
        ≤ (C * |V s - U s|) / s ^ 3 :=
          div_le_div_of_nonneg_right hstep (pow_pos hsp' 3).le
      _ = C * (|V s - U s| / s ^ 3) := by ring
  have hp := boxPath_poly_taylor (F := F) (u₀ := u₀) (x₀ := x₀) (B := B) (M := M) (N := N)
    (ξ := ξ) hF hK h0 hpoly
  have hsum := hLip.add hp
  have hsum' : Tendsto (fun s => (F (boxPath V X s) - F (boxPath U X s)) / s ^ 3 +
      (F (boxPath U X s) - (F (boxPath U X 0) +
        s * pathJet1 (boxT P E side t) B ξ F (boxPath U X 0) +
        s ^ 2 / 2 * pathJet2 (boxT P E side t) B (2 * M) ξ 0 F (boxPath U X 0) +
        s ^ 3 / 6 * pathJet3 (boxT P E side t) B (2 * M) (6 * N) ξ 0 0 F (boxPath U X 0))) /
        s ^ 3) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hsum
  refine hsum'.congr' ?_
  filter_upwards [eventually_ne_zero_gt] with s hs
  simp only [U, X]
  field_simp
  ring
end Rev128SecondOrderBarrier
