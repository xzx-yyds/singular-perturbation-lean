import SingularPerturbation.SecondOrder.Rev128SecQ1BarJetSlots
import SingularPerturbation.SecondOrder.Rev128SecQ1BarPathDeriv

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularSideSolver DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.SideJets ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
noncomputable def polyV (u₀ B M N : ℝ) : ℝ → ℝ :=
  fun s => u₀ + s * B + s ^ 2 * M + s ^ 3 * N
noncomputable def polyV1 (B M N : ℝ) : ℝ → ℝ := fun s => B + 2 * s * M + 3 * s ^ 2 * N
noncomputable def polyV2 (M N : ℝ) : ℝ → ℝ := fun s => 2 * M + 6 * s * N
noncomputable def polyV3 (N : ℝ) : ℝ → ℝ := fun _ => 6 * N
noncomputable def polyX (x₀ ξ : ℝ) : ℝ → ℝ := fun s => x₀ + s * ξ
theorem polyV_hasDeriv (u₀ B M N s : ℝ) :
    HasDerivAt (polyV u₀ B M N) (polyV1 B M N s) s := by
  have H := ((hasDerivAt_const s u₀).add ((hasDerivAt_id s).mul_const B)).add
    (((hasDerivAt_id s).pow 2).mul_const M) |>.add (((hasDerivAt_id s).pow 3).mul_const N)
  convert H using 1
  · funext x
    simp only [polyV, Pi.add_apply, Pi.pow_apply, id_eq]
  · simp only [polyV1, id_eq]
    ring
theorem polyV1_hasDeriv (B M N s : ℝ) :
    HasDerivAt (polyV1 B M N) (polyV2 M N s) s := by
  have H := (hasDerivAt_const s B).add
    ((((hasDerivAt_id s).const_mul 2).mul_const M).add
      ((((hasDerivAt_id s).pow 2).const_mul 3).mul_const N))
  convert H using 1
  · funext x
    simp only [polyV1, Pi.add_apply, Pi.pow_apply, id_eq]
    ring
  · simp only [polyV2, id_eq]
    ring
theorem polyV2_hasDeriv (M N s : ℝ) :
    HasDerivAt (polyV2 M N) (polyV3 N s) s := by
  have H := (hasDerivAt_const s (2 * M)).add
    (((hasDerivAt_id s).const_mul 6).mul_const N)
  convert H using 1
  · funext x
    simp only [polyV2, Pi.add_apply, id_eq]
  · simp only [polyV3]
    ring
theorem polyX_hasDeriv (x₀ ξ s : ℝ) :
    HasDerivAt (polyX x₀ ξ) ξ s := by
  have H := (hasDerivAt_const s x₀).add ((hasDerivAt_id s).mul_const ξ)
  convert H using 1
  · funext x
    simp only [polyX, Pi.add_apply, id_eq]
  · ring
theorem boxPath_poly_taylor {P : EquationData} {E : ℝ} {side : Side} {t : ℝ}
    {F : ((ℝ × ℝ) × ℝ) → ℝ} {u₀ x₀ B M N ξ : ℝ}
    (hF : ContDiffOn ℝ 4 F (boxT P E side t))
    (hK : UniqueDiffOn ℝ (boxT P E side t))
    (h0 : boxPath (polyV u₀ B M N) (polyX x₀ ξ) 0 ∈ boxT P E side t)
    (hpoly : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      boxPath (polyV u₀ B M N) (polyX x₀ ξ) s ∈ boxT P E side t) :
    Tendsto (fun s => (F (boxPath (polyV u₀ B M N) (polyX x₀ ξ) s) -
      (F (boxPath (polyV u₀ B M N) (polyX x₀ ξ) 0) +
        s * pathJet1 (boxT P E side t) B ξ F (boxPath (polyV u₀ B M N) (polyX x₀ ξ) 0) +
        s ^ 2 / 2 * pathJet2 (boxT P E side t) B (2 * M) ξ 0 F
          (boxPath (polyV u₀ B M N) (polyX x₀ ξ) 0) +
        s ^ 3 / 6 * pathJet3 (boxT P E side t) B (2 * M) (6 * N) ξ 0 0 F
          (boxPath (polyV u₀ B M N) (polyX x₀ ξ) 0))) / s ^ 3)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  change {s | boxPath (polyV u₀ B M N) (polyX x₀ ξ) s ∈ boxT P E side t} ∈ 𝓝[>] 0 at hpoly
  rw [Metric.mem_nhdsWithin_iff] at hpoly
  obtain ⟨δ, hδ, hmem⟩ := hpoly
  let V := polyV u₀ B M N
  let X := polyX x₀ ξ
  let S := Ici (0 : ℝ) ∩ Iio δ
  have hS0 : (0 : ℝ) ∈ S := by simp [S, hδ]
  have hSconv : Convex ℝ S := convex_Ici 0 |>.inter (convex_Iio δ)
  have hSuniq : UniqueDiffOn ℝ S := (uniqueDiffOn_Ici 0).inter isOpen_Iio
  have hmaps : MapsTo (boxPath V X) S (boxT P E side t) := by
    intro a ha
    by_cases ha0 : a = 0
    · simpa [ha0] using h0
    · apply hmem
      have hpos : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm ha0)
      refine ⟨?_, hpos⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hpos]
      exact ha.2
  have hpathC : ContDiff ℝ 4 (boxPath V X) := by
    unfold boxPath V X polyV polyX
    fun_prop
  have hFc : ContDiffOn ℝ 4 (fun s => F (boxPath V X s)) S :=
    hF.comp hpathC.contDiffOn hmaps
  have H := Real.taylor_tendsto (f := fun s => F (boxPath V X s)) (x₀ := 0) (n := 3)
    hSconv hS0 (hFc.of_le (by norm_num))
  have hincl : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝[S] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [tendsto_id.mono_left nhdsWithin_le_nhds |>.eventually
      (Iio_mem_nhds hδ), self_mem_nhdsWithin] with s hs hpos
    exact ⟨(show 0 < s from hpos).le, hs⟩
  have H' := H.comp hincl
  have hD1 : ∀ a ∈ S, HasDerivWithinAt (fun s => F (boxPath V X s))
      (pathJet1 (boxT P E side t) (polyV1 B M N a) ξ F (boxPath V X a)) S a := by
    intro a ha
    exact boxPath_jet1 (V := V) (X := X) (V1 := polyV1 B M N) (X1 := fun _ => ξ)
      (hF.of_le (by norm_num))
      (by simpa [V] using (polyV_hasDeriv u₀ B M N a).hasDerivWithinAt)
      (by simpa [X] using (polyX_hasDeriv x₀ ξ a).hasDerivWithinAt) ha hmaps
  have hD2 : ∀ a ∈ S, HasDerivWithinAt
      (fun s => pathJet1 (boxT P E side t) (polyV1 B M N s) ξ F (boxPath V X s))
      (pathJet2 (boxT P E side t) (polyV1 B M N a) (polyV2 M N a) ξ 0 F (boxPath V X a)) S a := by
    intro a ha
    exact boxPath_jet2 (V := V) (X := X) (V1 := polyV1 B M N) (V2 := polyV2 M N)
      (X1 := fun _ => ξ) (X2 := fun _ => 0) (hF.of_le (by norm_num)) hK
      (by simpa [V] using (polyV_hasDeriv u₀ B M N a).hasDerivWithinAt)
      (by simpa [X] using (polyX_hasDeriv x₀ ξ a).hasDerivWithinAt)
      (polyV1_hasDeriv B M N a).hasDerivWithinAt
      (by simpa using (hasDerivAt_const a ξ).hasDerivWithinAt (s := S)) ha hmaps
  have hD3 : ∀ a ∈ S, HasDerivWithinAt
      (fun s => pathJet2 (boxT P E side t) (polyV1 B M N s) (polyV2 M N s) ξ 0 F
        (boxPath V X s))
      (pathJet3 (boxT P E side t) (polyV1 B M N a) (polyV2 M N a) (polyV3 N a) ξ 0 0 F
        (boxPath V X a)) S a := by
    intro a ha
    exact boxPath_jet3 (V := V) (X := X) (V1 := polyV1 B M N) (V2 := polyV2 M N)
      (V3 := polyV3 N) (X1 := fun _ => ξ) (X2 := fun _ => 0) (X3 := fun _ => 0) hF hK
      (by simpa [V] using (polyV_hasDeriv u₀ B M N a).hasDerivWithinAt)
      (polyV1_hasDeriv B M N a).hasDerivWithinAt
      (polyV2_hasDeriv M N a).hasDerivWithinAt
      (by simpa [X] using (polyX_hasDeriv x₀ ξ a).hasDerivWithinAt)
      (by simpa using (hasDerivAt_const a ξ).hasDerivWithinAt (s := S))
      (by simpa using (hasDerivAt_const a (0 : ℝ)).hasDerivWithinAt (s := S)) ha hmaps
  have h1 : iteratedDerivWithin 1 (fun s => F (boxPath V X s)) S 0 =
      pathJet1 (boxT P E side t) B ξ F (boxPath V X 0) := by
    rw [iteratedDerivWithin_one]
    simpa [polyV1] using (hD1 0 hS0).derivWithin (hSuniq 0 hS0)
  have h1v : ∀ a ∈ S, iteratedDerivWithin 1 (fun s => F (boxPath V X s)) S a =
      pathJet1 (boxT P E side t) (polyV1 B M N a) ξ F (boxPath V X a) := by
    intro a ha
    rw [iteratedDerivWithin_one]
    exact (hD1 a ha).derivWithin (hSuniq a ha)
  have h2 : iteratedDerivWithin 2 (fun s => F (boxPath V X s)) S 0 =
      pathJet2 (boxT P E side t) B (2 * M) ξ 0 F (boxPath V X 0) := by
    rw [iteratedDerivWithin_succ, derivWithin_congr h1v (h1v 0 hS0)]
    simpa [polyV1, polyV2] using (hD2 0 hS0).derivWithin (hSuniq 0 hS0)
  have h2v : ∀ a ∈ S, iteratedDerivWithin 2 (fun s => F (boxPath V X s)) S a =
      pathJet2 (boxT P E side t) (polyV1 B M N a) (polyV2 M N a) ξ 0 F (boxPath V X a) := by
    intro a ha
    rw [iteratedDerivWithin_succ, derivWithin_congr h1v (h1v a ha)]
    exact (hD2 a ha).derivWithin (hSuniq a ha)
  have h3 : iteratedDerivWithin 3 (fun s => F (boxPath V X s)) S 0 =
      pathJet3 (boxT P E side t) B (2 * M) (6 * N) ξ 0 0 F (boxPath V X 0) := by
    rw [iteratedDerivWithin_succ, derivWithin_congr h2v (h2v 0 hS0)]
    simpa [polyV1, polyV2, polyV3] using (hD3 0 hS0).derivWithin (hSuniq 0 hS0)
  refine H'.congr' ?_
  filter_upwards [] with s
  simp only [Function.comp_def, sub_zero]
  rw [taylor_three_eval, h1, h2, h3]
  simp only [sub_zero]
  rfl
end Rev128SecondOrderBarrier
