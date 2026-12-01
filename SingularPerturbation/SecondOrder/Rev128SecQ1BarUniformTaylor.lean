import SingularPerturbation.SecondOrder.Rev128SecQ1BarCoefficientExpansion

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularSideSolver DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.SideJets ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
theorem boxPath_poly_mem_boxT
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {t ξ p h : ℝ}
    (hξ : ξ ∈ layerDomain side) (hh : 0 < h)
    {u₀ B M N : ℝ → ℝ}
    (hcu : ContinuousOn u₀ (Icc (p - h) (p + h)))
    (hcB : ContinuousOn B (Icc (p - h) (p + h)))
    (hcM : ContinuousOn M (Icc (p - h) (p + h)))
    (hcN : ContinuousOn N (Icc (p - h) (p + h)))
    (hu : ∀ q ∈ Icc (p - h) (p + h), u₀ q ∈ Ioo P.stateLo P.stateHi) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ ≤ E ∧ ∀ q ∈ Icc (p - h) (p + h), ∀ s ∈ Icc (0 : ℝ) s₀,
      boxPath (polyV (u₀ q) (B q) (M q) (N q)) (polyX (P.x0 t) ξ) s ∈ boxT P E side t := by
  let Kp : Set ℝ := Icc (p - h) (p + h)
  have hpKp : p ∈ Kp := ⟨by linarith, by linarith⟩
  have hneKp : Kp.Nonempty := ⟨p, hpKp⟩
  obtain ⟨q₁, hq₁, hmin⟩ := isCompact_Icc.exists_isMinOn hneKp hcu
  obtain ⟨q₂, hq₂, hmax⟩ := isCompact_Icc.exists_isMaxOn hneKp hcu
  have hu₁ := hu q₁ hq₁
  have hu₂ := hu q₂ hq₂
  let δu : ℝ := min (u₀ q₁ - P.stateLo) (P.stateHi - u₀ q₂)
  have hδu : 0 < δu := lt_min (by linarith [hu₁.1]) (by linarith [hu₂.2])
  obtain ⟨CB, hCB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcB
  obtain ⟨CM, hCM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcM
  obtain ⟨CN, hCN⟩ := isCompact_Icc.exists_bound_of_continuousOn hcN
  have hCB0 : 0 ≤ CB := (norm_nonneg (B p)).trans (hCB p hpKp)
  have hCM0 : 0 ≤ CM := (norm_nonneg (M p)).trans (hCM p hpKp)
  have hCN0 : 0 ≤ CN := (norm_nonneg (N p)).trans (hCN p hpKp)
  have hray := eventually_ray_mem_sideInterval (P := P) (side := side) (t := t) (ξ := ξ) i hξ
  change {s | P.x0 t + s * ξ ∈ sideInterval P side t} ∈ 𝓝[>] 0 at hray
  rw [Metric.mem_nhdsWithin_iff] at hray
  obtain ⟨δx, hδx, hmemx⟩ := hray
  have hKpos : 0 < CB + CM + CN + 1 := by linarith
  let s₀ : ℝ := min (min (δx / 2) E) (min 1 (δu / (2 * (CB + CM + CN + 1))))
  have hs₀ : 0 < s₀ := lt_min (lt_min (by linarith) i.toInputs.hE)
    (lt_min one_pos (div_pos hδu (by positivity)))
  have hs₀E : s₀ ≤ E := (min_le_left _ _).trans (min_le_right _ _)
  have hs₀1 : s₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hs₀x : s₀ < δx := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hs₀u : s₀ * (CB + CM + CN + 1) ≤ δu / 2 := by
    have h1 : s₀ ≤ δu / (2 * (CB + CM + CN + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc s₀ * (CB + CM + CN + 1)
        ≤ (δu / (2 * (CB + CM + CN + 1))) * (CB + CM + CN + 1) :=
          mul_le_mul_of_nonneg_right h1 hKpos.le
      _ = δu / 2 := by field_simp
  have hx0 : P.x0 t ∈ sideInterval P side t :=
    x0_mem_sideInterval (i.toInputs.h.geometry.interface_inside t)
  have hx1 : P.x0 t + s₀ * ξ ∈ sideInterval P side t := by
    apply hmemx
    refine ⟨?_, hs₀⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs₀]
    exact hs₀x
  refine ⟨s₀, hs₀, hs₀E, fun q hq s hs => ⟨⟨?_, ?_⟩, ⟨hs.1, hs.2.trans hs₀E⟩⟩⟩
  · have hB : |B q| ≤ CB := by simpa only [Real.norm_eq_abs] using hCB q hq
    have hM : |M q| ≤ CM := by simpa only [Real.norm_eq_abs] using hCM q hq
    have hN : |N q| ≤ CN := by simpa only [Real.norm_eq_abs] using hCN q hq
    have hs1 : s ≤ 1 := hs.2.trans hs₀1
    have hs2 : s ^ 2 ≤ s := by nlinarith [hs.1, hs1]
    have hs3 : s ^ 3 ≤ s := by
      have : 0 ≤ s ^ 2 := sq_nonneg s
      nlinarith [hs.1, hs1, hs2]
    have hdiff : |polyV (u₀ q) (B q) (M q) (N q) s - u₀ q| ≤ δu / 2 := by
      have hrew : polyV (u₀ q) (B q) (M q) (N q) s - u₀ q =
          s * B q + s ^ 2 * M q + s ^ 3 * N q := by simp [polyV]; ring
      rw [hrew]
      calc |s * B q + s ^ 2 * M q + s ^ 3 * N q|
          ≤ |s * B q + s ^ 2 * M q| + |s ^ 3 * N q| := abs_add_le _ _
        _ ≤ (|s * B q| + |s ^ 2 * M q|) + |s ^ 3 * N q| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ = s * |B q| + s ^ 2 * |M q| + s ^ 3 * |N q| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hs.1,
              abs_of_nonneg (sq_nonneg s), abs_of_nonneg (pow_nonneg hs.1 3)]
        _ ≤ s * CB + s * CM + s * CN := by
            have ha := mul_le_mul_of_nonneg_left hB hs.1
            have hb : s ^ 2 * |M q| ≤ s * CM := mul_le_mul hs2 hM (abs_nonneg _) hs.1
            have hc : s ^ 3 * |N q| ≤ s * CN := mul_le_mul hs3 hN (abs_nonneg _) hs.1
            linarith
        _ ≤ s₀ * (CB + CM + CN + 1) := by nlinarith [hs.1, hs.2]
        _ ≤ δu / 2 := hs₀u
    have hlo : P.stateLo < polyV (u₀ q) (B q) (M q) (N q) s := by
      have hm : u₀ q₁ ≤ u₀ q := hmin hq
      have hδ1 : δu ≤ u₀ q₁ - P.stateLo := min_le_left _ _
      linarith [(abs_le.mp hdiff).1]
    have hhi : polyV (u₀ q) (B q) (M q) (N q) s < P.stateHi := by
      have hm : u₀ q ≤ u₀ q₂ := hmax hq
      have hδ2 : δu ≤ P.stateHi - u₀ q₂ := min_le_right _ _
      linarith [(abs_le.mp hdiff).2]
    exact ⟨hlo.le, hhi.le⟩
  · have hconv := sideInterval_convex (P := P) side t
    have hw1 : 0 ≤ 1 - s / s₀ := by
      rw [sub_nonneg, div_le_one hs₀]
      exact hs.2
    have hw2 : 0 ≤ s / s₀ := div_nonneg hs.1 hs₀.le
    have hw3 : (1 - s / s₀) + s / s₀ = 1 := by ring
    have hcomb := hconv hx0 hx1 hw1 hw2 hw3
    have heq : (1 - s / s₀) • P.x0 t + (s / s₀) • (P.x0 t + s₀ * ξ) =
        polyX (P.x0 t) ξ s := by
      simp only [smul_eq_mul, polyX]
      field_simp [hs₀.ne']
      ring
    rwa [heq] at hcomb
private theorem continuousOn_pathDiff_comp {α : Type} [TopologicalSpace α]
    {K : Set ((ℝ × ℝ) × ℝ)} {S : Set α}
    {F : ((ℝ × ℝ) × ℝ) → ℝ} (hK : UniqueDiffOn ℝ K) (hF : ContDiffOn ℝ 1 F K)
    {γ : α → (ℝ × ℝ) × ℝ} (hcγ : ContinuousOn γ S) (hmap : MapsTo γ S K)
    {v w : α → ℝ} (hcv : ContinuousOn v S) (hcw : ContinuousOn w S) :
    ContinuousOn (fun z => pathDiff K (v z) (w z) F (γ z)) S := by
  have hU : ContinuousOn (fun z => jetAlong K ((1, 0), 0) 1 F (γ z)) S :=
    (contDiffOn_jetAlong (v := ((1, 0), 0)) (n := 1) (k := 0) hK
      (hF.of_le (by norm_num))).continuousOn.comp hcγ hmap
  have hX : ContinuousOn (fun z => jetAlong K ((0, 1), 0) 1 F (γ z)) S :=
    (contDiffOn_jetAlong (v := ((0, 1), 0)) (n := 1) (k := 0) hK
      (hF.of_le (by norm_num))).continuousOn.comp hcγ hmap
  have hE : ContinuousOn (fun z => jetAlong K ((0, 0), 1) 1 F (γ z)) S :=
    (contDiffOn_jetAlong (v := ((0, 0), 1)) (n := 1) (k := 0) hK
      (hF.of_le (by norm_num))).continuousOn.comp hcγ hmap
  unfold pathDiff
  exact ((hU.mul hcv).add (hX.mul hcw)).add hE
private theorem continuousOn_pathJet2_comp {α : Type} [TopologicalSpace α]
    {K : Set ((ℝ × ℝ) × ℝ)} {S : Set α} {F : ((ℝ × ℝ) × ℝ) → ℝ}
    (hK : UniqueDiffOn ℝ K) (hF : ContDiffOn ℝ 2 F K)
    {γ : α → (ℝ × ℝ) × ℝ} (hcγ : ContinuousOn γ S) (hmap : MapsTo γ S K)
    {v1 v2 : α → ℝ} (hcv1 : ContinuousOn v1 S) (hcv2 : ContinuousOn v2 S) (ξ : ℝ) :
    ContinuousOn (fun z => pathJet2 K (v1 z) (v2 z) ξ 0 F (γ z)) S := by
  have hcJ1 : ∀ v, ContDiffOn ℝ 1 (jetAlong K v 1 F) K := fun v =>
    contDiffOn_jetAlong (n := 1) (k := 1) hK (hF.of_le (by norm_num))
  have hcUU : ContinuousOn (fun z => jetAlong K ((1, 0), 0) 1 F (γ z)) S :=
    (hcJ1 ((1, 0), 0)).continuousOn.comp hcγ hmap
  have hcXX : ContinuousOn (fun z => jetAlong K ((0, 1), 0) 1 F (γ z)) S :=
    (hcJ1 ((0, 1), 0)).continuousOn.comp hcγ hmap
  have hcξ : ContinuousOn (fun _ : α => ξ) S := continuousOn_const
  have hc0 : ContinuousOn (fun _ : α => (0 : ℝ)) S := continuousOn_const
  have hdU := continuousOn_pathDiff_comp hK (hcJ1 ((1, 0), 0)) hcγ hmap hcv1 hcξ
  have hdX := continuousOn_pathDiff_comp hK (hcJ1 ((0, 1), 0)) hcγ hmap hcv1 hcξ
  have hdE := continuousOn_pathDiff_comp hK (hcJ1 ((0, 0), 1)) hcγ hmap hcv1 hcξ
  unfold pathJet2
  exact (((hdU.mul hcv1).add (hcUU.mul hcv2)).add ((hdX.mul hcξ).add (hcXX.mul hc0))).add hdE
private theorem continuousOn_pathJet3_comp
    {K : Set ((ℝ × ℝ) × ℝ)} {S : Set (ℝ × ℝ)} {F : ((ℝ × ℝ) × ℝ) → ℝ}
    (hK : UniqueDiffOn ℝ K) (hF : ContDiffOn ℝ 3 F K)
    {γ : ℝ × ℝ → (ℝ × ℝ) × ℝ} (hcγ : ContinuousOn γ S) (hmap : MapsTo γ S K)
    {v1 v2 v3 : ℝ × ℝ → ℝ}
    (hcv1 : ContinuousOn v1 S) (hcv2 : ContinuousOn v2 S) (hcv3 : ContinuousOn v3 S) (ξ : ℝ) :
    ContinuousOn (fun z => pathJet3 K (v1 z) (v2 z) (v3 z) ξ 0 0 F (γ z)) S := by
  have hcJ1 : ∀ v, ContDiffOn ℝ 2 (jetAlong K v 1 F) K := fun v =>
    contDiffOn_jetAlong (n := 1) (k := 2) hK (hF.of_le (by norm_num))
  have hcJ2 : ∀ v w, ContDiffOn ℝ 1 (jetAlong K w 1 (jetAlong K v 1 F)) K := fun v w =>
    contDiffOn_jetAlong (n := 1) (k := 1) hK ((hcJ1 v).of_le (by norm_num))
  have hcJ1' : ∀ v, ContDiffOn ℝ 1 (jetAlong K v 1 F) K := fun v => (hcJ1 v).of_le (by norm_num)
  have hcξ : ContinuousOn (fun _ : ℝ × ℝ => ξ) S := continuousOn_const
  have hc0 : ContinuousOn (fun _ : ℝ × ℝ => (0 : ℝ)) S := continuousOn_const
  have hc2 : ContinuousOn (fun _ : ℝ × ℝ => (2 : ℝ)) S := continuousOn_const
  have hUU : ContinuousOn (fun z => jetAlong K ((1, 0), 0) 1 (jetAlong K ((1, 0), 0) 1 F) (γ z)) S :=
    (hcJ2 ((1, 0), 0) ((1, 0), 0)).continuousOn.comp hcγ hmap
  have hXU : ContinuousOn (fun z => jetAlong K ((0, 1), 0) 1 (jetAlong K ((1, 0), 0) 1 F) (γ z)) S :=
    (hcJ2 ((1, 0), 0) ((0, 1), 0)).continuousOn.comp hcγ hmap
  have hUX : ContinuousOn (fun z => jetAlong K ((1, 0), 0) 1 (jetAlong K ((0, 1), 0) 1 F) (γ z)) S :=
    (hcJ2 ((0, 1), 0) ((1, 0), 0)).continuousOn.comp hcγ hmap
  have hXX : ContinuousOn (fun z => jetAlong K ((0, 1), 0) 1 (jetAlong K ((0, 1), 0) 1 F) (γ z)) S :=
    (hcJ2 ((0, 1), 0) ((0, 1), 0)).continuousOn.comp hcγ hmap
  have hUE : ContinuousOn (fun z => jetAlong K ((1, 0), 0) 1 (jetAlong K ((0, 0), 1) 1 F) (γ z)) S :=
    (hcJ2 ((0, 0), 1) ((1, 0), 0)).continuousOn.comp hcγ hmap
  have hXE : ContinuousOn (fun z => jetAlong K ((0, 1), 0) 1 (jetAlong K ((0, 0), 1) 1 F) (γ z)) S :=
    (hcJ2 ((0, 0), 1) ((0, 1), 0)).continuousOn.comp hcγ hmap
  have hdUU := continuousOn_pathDiff_comp hK (hcJ2 ((1, 0), 0) ((1, 0), 0)) hcγ hmap hcv1 hcξ
  have hdXU := continuousOn_pathDiff_comp hK (hcJ2 ((1, 0), 0) ((0, 1), 0)) hcγ hmap hcv1 hcξ
  have hdEU := continuousOn_pathDiff_comp hK (hcJ2 ((1, 0), 0) ((0, 0), 1)) hcγ hmap hcv1 hcξ
  have hdUX := continuousOn_pathDiff_comp hK (hcJ2 ((0, 1), 0) ((1, 0), 0)) hcγ hmap hcv1 hcξ
  have hdXX := continuousOn_pathDiff_comp hK (hcJ2 ((0, 1), 0) ((0, 1), 0)) hcγ hmap hcv1 hcξ
  have hdEX := continuousOn_pathDiff_comp hK (hcJ2 ((0, 1), 0) ((0, 0), 1)) hcγ hmap hcv1 hcξ
  have hdUE := continuousOn_pathDiff_comp hK (hcJ2 ((0, 0), 1) ((1, 0), 0)) hcγ hmap hcv1 hcξ
  have hdXE := continuousOn_pathDiff_comp hK (hcJ2 ((0, 0), 1) ((0, 1), 0)) hcγ hmap hcv1 hcξ
  have hdEE := continuousOn_pathDiff_comp hK (hcJ2 ((0, 0), 1) ((0, 0), 1)) hcγ hmap hcv1 hcξ
  have hdU := continuousOn_pathDiff_comp hK (hcJ1' ((1, 0), 0)) hcγ hmap hcv1 hcξ
  have hdX := continuousOn_pathDiff_comp hK (hcJ1' ((0, 1), 0)) hcγ hmap hcv1 hcξ
  have hU0 : ContinuousOn (fun z => jetAlong K ((1, 0), 0) 1 F (γ z)) S :=
    (hcJ1' ((1, 0), 0)).continuousOn.comp hcγ hmap
  have hX0 : ContinuousOn (fun z => jetAlong K ((0, 1), 0) 1 F (γ z)) S :=
    (hcJ1' ((0, 1), 0)).continuousOn.comp hcγ hmap
  have hblock1 := ((((((hdUU.mul hcv1).add (hUU.mul hcv2)).add
    ((hdXU.mul hcξ).add (hXU.mul hc0))).add hdEU).mul hcv1).add
    ((hc2.smul hdU).mul hcv2)).add (hU0.mul hcv3)
  have hblock2 := ((((((hdUX.mul hcv1).add (hUX.mul hcv2)).add
    ((hdXX.mul hcξ).add (hXX.mul hc0))).add hdEX).mul hcξ).add
    ((hc2.smul hdX).mul hc0)).add (hX0.mul hc0)
  have hblock3 := (((hdUE.mul hcv1).add (hUE.mul hcv2)).add
    ((hdXE.mul hcξ).add (hXE.mul hc0))).add hdEE
  unfold pathJet3
  exact (hblock1.add hblock2).add hblock3
private theorem poly_taylor3_at
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ)
    {F : ((ℝ × ℝ) × ℝ) → ℝ} (hF : ContDiffOn ℝ 4 F (boxT P E side t))
    {ξ u₀ B M N s₀ s ε : ℝ} (hs : 0 < s) (hs_s0 : s < s₀)
    (hmap : MapsTo (boxPath (polyV u₀ B M N) (polyX (P.x0 t) ξ)) (Icc 0 s₀) (boxT P E side t))
    (hosc : ∀ τ ∈ Ioo 0 s,
      |pathJet3 (boxT P E side t) (polyV1 B M N τ) (polyV2 M N τ) (polyV3 N τ) ξ 0 0 F
          (boxPath (polyV u₀ B M N) (polyX (P.x0 t) ξ) τ) -
        pathJet3 (boxT P E side t) B (2 * M) (6 * N) ξ 0 0 F ((u₀, P.x0 t), 0)| ≤ ε) :
    |F (boxPath (polyV u₀ B M N) (polyX (P.x0 t) ξ) s) -
        pathTaylor (boxT P E side t) F ((u₀, P.x0 t), 0) ξ B M N s| ≤ ε * s ^ 3 := by
  let K := boxT P E side t
  have hK : UniqueDiffOn ℝ K := boxT_uniqueDiff i side t
  have hF3 : ContDiffOn ℝ 3 F K := hF.of_le (by norm_num)
  have hF2 : ContDiffOn ℝ 2 F K := hF.of_le (by norm_num)
  have hF1 : ContDiffOn ℝ 1 F K := hF.of_le (by norm_num)
  let Vq := polyV u₀ B M N
  let X := polyX (P.x0 t) ξ
  let S := Icc (0 : ℝ) s₀
  have hsub : Icc (min 0 s) (max 0 s) ⊆ S := by
    rw [min_eq_left hs.le, max_eq_right hs.le]
    exact fun τ hτ => ⟨hτ.1, hτ.2.trans hs_s0.le⟩
  have hcm0 : ContinuousOn (boxPath Vq X) (Icc (min 0 s) (max 0 s)) := by
    have hV : ContinuousOn Vq S :=
      ((continuousOn_const.add (continuousOn_id.mul continuousOn_const)).add
        ((continuousOn_id.pow 2).mul continuousOn_const)).add
        ((continuousOn_id.pow 3).mul continuousOn_const)
    have hX : ContinuousOn X S := continuousOn_const.add (continuousOn_id.mul continuousOn_const)
    exact ((hV.prodMk hX).prodMk continuousOn_id).mono hsub
  have hmap0 : MapsTo (boxPath Vq X) (Icc (min 0 s) (max 0 s)) K := hmap.mono_left hsub
  have hcv1 : ContinuousOn (polyV1 B M N) (Icc (min 0 s) (max 0 s)) :=
    ((continuousOn_const.add ((continuousOn_const.mul continuousOn_id).mul continuousOn_const)).add
      ((continuousOn_const.mul (continuousOn_id.pow 2)).mul continuousOn_const)).mono hsub
  have hcv2 : ContinuousOn (polyV2 M N) (Icc (min 0 s) (max 0 s)) :=
    (continuousOn_const.add ((continuousOn_const.mul continuousOn_id).mul continuousOn_const)).mono hsub
  have hc0 : ContinuousOn (fun τ => F (boxPath Vq X τ)) (Icc (min 0 s) (max 0 s)) :=
    hF.continuousOn.comp hcm0 hmap0
  have hc1 : ContinuousOn (fun τ => pathJet1 K (polyV1 B M N τ) ξ F (boxPath Vq X τ))
      (Icc (min 0 s) (max 0 s)) :=
    continuousOn_pathDiff_comp hK hF1 hcm0 hmap0 hcv1 continuousOn_const
  have hc2 : ContinuousOn (fun τ => pathJet2 K (polyV1 B M N τ) (polyV2 M N τ) ξ 0 F
      (boxPath Vq X τ)) (Icc (min 0 s) (max 0 s)) :=
    continuousOn_pathJet2_comp hK hF2 hcm0 hmap0 hcv1 hcv2 ξ
  have hD1 : ∀ τ ∈ Ioo (min 0 s) (max 0 s), HasDerivAt (fun r => F (boxPath Vq X r))
      (pathJet1 K (polyV1 B M N τ) ξ F (boxPath Vq X τ)) τ := by
    intro τ hτ
    rw [min_eq_left hs.le, max_eq_right hs.le] at hτ
    have hτ' : τ ∈ Ioo 0 s₀ := ⟨hτ.1, hτ.2.trans hs_s0⟩
    exact (boxPath_jet1 (V := Vq) (X := X) (V1 := polyV1 B M N) (X1 := fun _ => ξ)
      hF1 (polyV_hasDeriv u₀ B M N τ).hasDerivWithinAt
      (polyX_hasDeriv (P.x0 t) ξ τ).hasDerivWithinAt (Ioo_subset_Icc_self hτ') hmap).hasDerivAt
      (Icc_mem_nhds hτ'.1 hτ'.2)
  have hD2 : ∀ τ ∈ Ioo (min 0 s) (max 0 s), HasDerivAt
      (fun r => pathJet1 K (polyV1 B M N r) ξ F (boxPath Vq X r))
      (pathJet2 K (polyV1 B M N τ) (polyV2 M N τ) ξ 0 F (boxPath Vq X τ)) τ := by
    intro τ hτ
    rw [min_eq_left hs.le, max_eq_right hs.le] at hτ
    have hτ' : τ ∈ Ioo 0 s₀ := ⟨hτ.1, hτ.2.trans hs_s0⟩
    exact (boxPath_jet2 (V := Vq) (X := X) (V1 := polyV1 B M N)
      (V2 := polyV2 M N) (X1 := fun _ => ξ) (X2 := fun _ => 0) hF2 hK
      (polyV_hasDeriv u₀ B M N τ).hasDerivWithinAt
      (polyX_hasDeriv (P.x0 t) ξ τ).hasDerivWithinAt
      (polyV1_hasDeriv B M N τ).hasDerivWithinAt
      (by simpa using (hasDerivAt_const τ ξ).hasDerivWithinAt (s := S))
      (Ioo_subset_Icc_self hτ') hmap).hasDerivAt (Icc_mem_nhds hτ'.1 hτ'.2)
  have hD3 : ∀ τ ∈ Ioo (min 0 s) (max 0 s), HasDerivAt
      (fun r => pathJet2 K (polyV1 B M N r) (polyV2 M N r) ξ 0 F (boxPath Vq X r))
      (pathJet3 K (polyV1 B M N τ) (polyV2 M N τ) (polyV3 N τ) ξ 0 0 F (boxPath Vq X τ)) τ := by
    intro τ hτ
    rw [min_eq_left hs.le, max_eq_right hs.le] at hτ
    have hτ' : τ ∈ Ioo 0 s₀ := ⟨hτ.1, hτ.2.trans hs_s0⟩
    exact (boxPath_jet3 (V := Vq) (X := X) (V1 := polyV1 B M N)
      (V2 := polyV2 M N) (V3 := polyV3 N) (X1 := fun _ => ξ)
      (X2 := fun _ => 0) (X3 := fun _ => 0) hF hK
      (polyV_hasDeriv u₀ B M N τ).hasDerivWithinAt
      (polyV1_hasDeriv B M N τ).hasDerivWithinAt
      (polyV2_hasDeriv M N τ).hasDerivWithinAt
      (polyX_hasDeriv (P.x0 t) ξ τ).hasDerivWithinAt
      (by simpa using (hasDerivAt_const τ ξ).hasDerivWithinAt (s := S))
      (by simpa using (hasDerivAt_const τ (0 : ℝ)).hasDerivWithinAt (s := S))
      (Ioo_subset_Icc_self hτ') hmap).hasDerivAt (Icc_mem_nhds hτ'.1 hτ'.2)
  have hosc' : ∀ τ ∈ Ioo (min 0 s) (max 0 s),
      |pathJet3 K (polyV1 B M N τ) (polyV2 M N τ) (polyV3 N τ) ξ 0 0 F (boxPath Vq X τ) -
        pathJet3 K B (2 * M) (6 * N) ξ 0 0 F (boxPath Vq X 0)| ≤ ε := by
    intro τ hτ
    rw [min_eq_left hs.le, max_eq_right hs.le] at hτ
    have h0eq : boxPath Vq X 0 = ((u₀, P.x0 t), 0) := by simp [Vq, X, boxPath, polyV, polyX]
    rw [h0eq]
    exact hosc τ hτ
  have H := abs_sub_slope_taylor_three_between hc0 hc1 hc2 hD1 hD2 hD3 hosc'
  rw [min_eq_left hs.le, max_eq_right hs.le, sub_zero] at H
  have h0eq : boxPath Vq X 0 = ((u₀, P.x0 t), 0) := by simp [Vq, X, boxPath, polyV, polyX]
  have h1eq : polyV1 B M N 0 = B := by simp [polyV1]
  have h2eq : polyV2 M N 0 = 2 * M := by simp [polyV2]
  rw [h0eq, h1eq, h2eq] at H
  have hT : pathTaylor K F ((u₀, P.x0 t), 0) ξ B M N s =
      F ((u₀, P.x0 t), 0) + s * pathJet1 K B ξ F ((u₀, P.x0 t), 0) +
      s ^ 2 / 2 * pathJet2 K B (2 * M) ξ 0 F ((u₀, P.x0 t), 0) +
      s ^ 3 / 6 * pathJet3 K B (2 * M) (6 * N) ξ 0 0 F ((u₀, P.x0 t), 0) := by
    simp only [pathTaylor, pathSecond, pathThird]
    ring
  rw [hT]
  have h_eq : |F (boxPath Vq X s) - (F ((u₀, P.x0 t), 0) + s * pathJet1 K B ξ F ((u₀, P.x0 t), 0) +
      s ^ 2 / 2 * pathJet2 K B (2 * M) ξ 0 F ((u₀, P.x0 t), 0) +
      s ^ 3 / 6 * pathJet3 K B (2 * M) (6 * N) ξ 0 0 F ((u₀, P.x0 t), 0))| =
      |F (boxPath Vq X s) - F ((u₀, P.x0 t), 0) - s * pathJet1 K B ξ F ((u₀, P.x0 t), 0) -
      s ^ 2 / 2 * pathJet2 K B (2 * M) ξ 0 F ((u₀, P.x0 t), 0) -
      s ^ 3 / 6 * pathJet3 K B (2 * M) (6 * N) ξ 0 0 F ((u₀, P.x0 t), 0)| := by
    congr 1; ring
  rw [h_eq]
  exact H
private theorem poly_taylor2_at
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ)
    {F : ((ℝ × ℝ) × ℝ) → ℝ} (hF : ContDiffOn ℝ 3 F (boxT P E side t))
    {ξ u₀ B M N s₀ s ε : ℝ} (hs : 0 < s) (hs_s0 : s < s₀)
    (hmap : MapsTo (boxPath (polyV u₀ B M N) (polyX (P.x0 t) ξ)) (Icc 0 s₀) (boxT P E side t))
    (hosc : ∀ τ ∈ Ioo 0 s,
      |pathJet2 (boxT P E side t) (polyV1 B M N τ) (polyV2 M N τ) ξ 0 F
          (boxPath (polyV u₀ B M N) (polyX (P.x0 t) ξ) τ) -
        pathJet2 (boxT P E side t) B (2 * M) ξ 0 F ((u₀, P.x0 t), 0)| ≤ ε) :
    |F (boxPath (polyV u₀ B M N) (polyX (P.x0 t) ξ) s) -
        (F ((u₀, P.x0 t), 0) + s * pathJet1 (boxT P E side t) B ξ F ((u₀, P.x0 t), 0) +
          s ^ 2 * pathSecond (boxT P E side t) F ((u₀, P.x0 t), 0) ξ B M)| ≤ ε * s ^ 2 := by
  let K := boxT P E side t
  have hK : UniqueDiffOn ℝ K := boxT_uniqueDiff i side t
  have hF2 : ContDiffOn ℝ 2 F K := hF.of_le (by norm_num)
  have hF1 : ContDiffOn ℝ 1 F K := hF.of_le (by norm_num)
  let Vq := polyV u₀ B M N
  let X := polyX (P.x0 t) ξ
  let S := Icc (0 : ℝ) s₀
  have hsub : Icc (min 0 s) (max 0 s) ⊆ S := by
    rw [min_eq_left hs.le, max_eq_right hs.le]
    exact fun τ hτ => ⟨hτ.1, hτ.2.trans hs_s0.le⟩
  have hcm0 : ContinuousOn (boxPath Vq X) (Icc (min 0 s) (max 0 s)) := by
    have hV : ContinuousOn Vq S :=
      ((continuousOn_const.add (continuousOn_id.mul continuousOn_const)).add
        ((continuousOn_id.pow 2).mul continuousOn_const)).add
        ((continuousOn_id.pow 3).mul continuousOn_const)
    have hX : ContinuousOn X S := continuousOn_const.add (continuousOn_id.mul continuousOn_const)
    exact ((hV.prodMk hX).prodMk continuousOn_id).mono hsub
  have hmap0 : MapsTo (boxPath Vq X) (Icc (min 0 s) (max 0 s)) K := hmap.mono_left hsub
  have hcv1 : ContinuousOn (polyV1 B M N) (Icc (min 0 s) (max 0 s)) :=
    ((continuousOn_const.add ((continuousOn_const.mul continuousOn_id).mul continuousOn_const)).add
      ((continuousOn_const.mul (continuousOn_id.pow 2)).mul continuousOn_const)).mono hsub
  have hc0 : ContinuousOn (fun τ => F (boxPath Vq X τ)) (Icc (min 0 s) (max 0 s)) :=
    hF.continuousOn.comp hcm0 hmap0
  have hc1 : ContinuousOn (fun τ => pathJet1 K (polyV1 B M N τ) ξ F (boxPath Vq X τ))
      (Icc (min 0 s) (max 0 s)) :=
    continuousOn_pathDiff_comp hK hF1 hcm0 hmap0 hcv1 continuousOn_const
  have hD1 : ∀ τ ∈ Ioo (min 0 s) (max 0 s), HasDerivAt (fun r => F (boxPath Vq X r))
      (pathJet1 K (polyV1 B M N τ) ξ F (boxPath Vq X τ)) τ := by
    intro τ hτ
    rw [min_eq_left hs.le, max_eq_right hs.le] at hτ
    have hτ' : τ ∈ Ioo 0 s₀ := ⟨hτ.1, hτ.2.trans hs_s0⟩
    exact (boxPath_jet1 (V := Vq) (X := X) (V1 := polyV1 B M N) (X1 := fun _ => ξ)
      hF1 (polyV_hasDeriv u₀ B M N τ).hasDerivWithinAt
      (polyX_hasDeriv (P.x0 t) ξ τ).hasDerivWithinAt (Ioo_subset_Icc_self hτ') hmap).hasDerivAt
      (Icc_mem_nhds hτ'.1 hτ'.2)
  have hD2 : ∀ τ ∈ Ioo (min 0 s) (max 0 s), HasDerivAt
      (fun r => pathJet1 K (polyV1 B M N r) ξ F (boxPath Vq X r))
      (pathJet2 K (polyV1 B M N τ) (polyV2 M N τ) ξ 0 F (boxPath Vq X τ)) τ := by
    intro τ hτ
    rw [min_eq_left hs.le, max_eq_right hs.le] at hτ
    have hτ' : τ ∈ Ioo 0 s₀ := ⟨hτ.1, hτ.2.trans hs_s0⟩
    exact (boxPath_jet2 (V := Vq) (X := X) (V1 := polyV1 B M N)
      (V2 := polyV2 M N) (X1 := fun _ => ξ) (X2 := fun _ => 0) hF2 hK
      (polyV_hasDeriv u₀ B M N τ).hasDerivWithinAt
      (polyX_hasDeriv (P.x0 t) ξ τ).hasDerivWithinAt
      (polyV1_hasDeriv B M N τ).hasDerivWithinAt
      (by simpa using (hasDerivAt_const τ ξ).hasDerivWithinAt (s := S))
      (Ioo_subset_Icc_self hτ') hmap).hasDerivAt (Icc_mem_nhds hτ'.1 hτ'.2)
  have hosc' : ∀ τ ∈ Ioo (min 0 s) (max 0 s),
      |pathJet2 K (polyV1 B M N τ) (polyV2 M N τ) ξ 0 F (boxPath Vq X τ) -
        pathJet2 K B (2 * M) ξ 0 F (boxPath Vq X 0)| ≤ ε := by
    intro τ hτ
    rw [min_eq_left hs.le, max_eq_right hs.le] at hτ
    have h0eq : boxPath Vq X 0 = ((u₀, P.x0 t), 0) := by simp [Vq, X, boxPath, polyV, polyX]
    rw [h0eq]
    exact hosc τ hτ
  have H := abs_sub_slope_taylor_two_between hc0 hc1 hD1 hD2 hosc'
  rw [min_eq_left hs.le, max_eq_right hs.le, sub_zero] at H
  have h0eq : boxPath Vq X 0 = ((u₀, P.x0 t), 0) := by simp [Vq, X, boxPath, polyV, polyX]
  have h1eq : polyV1 B M N 0 = B := by simp [polyV1]
  rw [h0eq, h1eq] at H
  have hT : F ((u₀, P.x0 t), 0) + s * pathJet1 K B ξ F ((u₀, P.x0 t), 0) +
      s ^ 2 * pathSecond K F ((u₀, P.x0 t), 0) ξ B M =
      F ((u₀, P.x0 t), 0) + s * pathJet1 K B ξ F ((u₀, P.x0 t), 0) +
      s ^ 2 / 2 * pathJet2 K B (2 * M) ξ 0 F ((u₀, P.x0 t), 0) := by
    simp only [pathSecond]; ring
  rw [hT]
  have h_eq : |F (boxPath Vq X s) - (F ((u₀, P.x0 t), 0) + s * pathJet1 K B ξ F ((u₀, P.x0 t), 0) +
      s ^ 2 / 2 * pathJet2 K B (2 * M) ξ 0 F ((u₀, P.x0 t), 0))| =
      |F (boxPath Vq X s) - F ((u₀, P.x0 t), 0) - s * pathJet1 K B ξ F ((u₀, P.x0 t), 0) -
      s ^ 2 / 2 * pathJet2 K B (2 * M) ξ 0 F ((u₀, P.x0 t), 0)| := by
    congr 1; ring
  rw [h_eq]
  exact H
theorem boxPath_poly_taylor3_uniform
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {t ξ p h : ℝ}
    {F : ((ℝ × ℝ) × ℝ) → ℝ} (hF : ContDiffOn ℝ 4 F (boxT P E side t))
    (hξ : ξ ∈ layerDomain side) (hh : 0 < h)
    {u₀ B M N : ℝ → ℝ}
    (hcu : ContinuousOn u₀ (Icc (p - h) (p + h)))
    (hcB : ContinuousOn B (Icc (p - h) (p + h)))
    (hcM : ContinuousOn M (Icc (p - h) (p + h)))
    (hcN : ContinuousOn N (Icc (p - h) (p + h)))
    (hu : ∀ q ∈ Icc (p - h) (p + h), u₀ q ∈ Ioo P.stateLo P.stateHi)
    {l : ℝ → ℝ} (hl : Tendsto l (𝓝[>] (0 : ℝ)) (𝓝 p)) :
    Tendsto (fun s => (F (boxPath (polyV (u₀ (l s)) (B (l s)) (M (l s)) (N (l s)))
      (polyX (P.x0 t) ξ) s) -
      pathTaylor (boxT P E side t) F ((u₀ (l s), P.x0 t), 0) ξ
        (B (l s)) (M (l s)) (N (l s)) s) / s ^ 3)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let Kp : Set ℝ := Icc (p - h) (p + h)
  let K := boxT P E side t
  have hK : UniqueDiffOn ℝ K := boxT_uniqueDiff i side t
  obtain ⟨s₀, hs₀, _, hmem⟩ :=
    boxPath_poly_mem_boxT i side hξ hh hcu hcB hcM hcN hu
  let D : Set (ℝ × ℝ) := Kp ×ˢ Icc 0 s₀
  let γ : ℝ × ℝ → (ℝ × ℝ) × ℝ := fun z =>
    boxPath (polyV (u₀ z.1) (B z.1) (M z.1) (N z.1)) (polyX (P.x0 t) ξ) z.2
  have hcγ : ContinuousOn γ D := by
    have hcu' : ContinuousOn (fun z : ℝ × ℝ => u₀ z.1) D := hcu.comp continuousOn_fst (fun _ hz => hz.1)
    have hcB' : ContinuousOn (fun z : ℝ × ℝ => B z.1) D := hcB.comp continuousOn_fst (fun _ hz => hz.1)
    have hcM' : ContinuousOn (fun z : ℝ × ℝ => M z.1) D := hcM.comp continuousOn_fst (fun _ hz => hz.1)
    have hcN' : ContinuousOn (fun z : ℝ × ℝ => N z.1) D := hcN.comp continuousOn_fst (fun _ hz => hz.1)
    have hV : ContinuousOn (fun z : ℝ × ℝ => polyV (u₀ z.1) (B z.1) (M z.1) (N z.1) z.2) D :=
      ((hcu'.add (continuousOn_snd.mul hcB')).add ((continuousOn_snd.pow 2).mul hcM')).add
        ((continuousOn_snd.pow 3).mul hcN')
    have hX : ContinuousOn (fun z : ℝ × ℝ => polyX (P.x0 t) ξ z.2) D :=
      continuousOn_const.add (continuousOn_snd.mul continuousOn_const)
    exact (hV.prodMk hX).prodMk continuousOn_snd
  have hmapγ : MapsTo γ D K := fun z hz => hmem z.1 hz.1 z.2 hz.2
  let v1 : ℝ × ℝ → ℝ := fun z => polyV1 (B z.1) (M z.1) (N z.1) z.2
  let v2 : ℝ × ℝ → ℝ := fun z => polyV2 (M z.1) (N z.1) z.2
  let v3 : ℝ × ℝ → ℝ := fun z => polyV3 (N z.1) z.2
  have hcv1 : ContinuousOn v1 D :=
    ((hcB.comp continuousOn_fst (fun _ hz => hz.1)).add
      ((continuousOn_const.mul continuousOn_snd).mul
        (hcM.comp continuousOn_fst (fun _ hz => hz.1)))).add
      ((continuousOn_const.mul (continuousOn_snd.pow 2)).mul
        (hcN.comp continuousOn_fst (fun _ hz => hz.1)))
  have hcv2 : ContinuousOn v2 D :=
    (continuousOn_const.mul (hcM.comp continuousOn_fst (fun _ hz => hz.1))).add
      ((continuousOn_const.mul continuousOn_snd).mul
        (hcN.comp continuousOn_fst (fun _ hz => hz.1)))
  have hcv3 : ContinuousOn v3 D :=
    continuousOn_const.mul (hcN.comp continuousOn_fst (fun _ hz => hz.1))
  have hcg3 := continuousOn_pathJet3_comp hK (hF.of_le (by norm_num)) hcγ hmapγ hcv1 hcv2 hcv3 ξ
  have hDcomp : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have hUC := hDcomp.uniformContinuousOn_of_continuous hcg3
  rw [Metric.uniformContinuousOn_iff] at hUC
  have hbound : ∀ ε > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ),
      |(F (boxPath (polyV (u₀ (l s)) (B (l s)) (M (l s)) (N (l s))) (polyX (P.x0 t) ξ) s) -
        pathTaylor K F ((u₀ (l s), P.x0 t), 0) ξ (B (l s)) (M (l s)) (N (l s)) s) / s ^ 3| ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ, hδb⟩ := hUC ε hε
    have hlKp : ∀ᶠ s in 𝓝[>] (0 : ℝ), l s ∈ Kp :=
      hl.eventually (Icc_mem_nhds (by linarith) (by linarith))
    have hsmin : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < min s₀ δ :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds (lt_min hs₀ hδ))
    filter_upwards [self_mem_nhdsWithin, hlKp, hsmin] with s hs hls hsδ
    have hspos : 0 < s := hs
    have hpt := poly_taylor3_at i side t hF hspos (hsδ.trans_le (min_le_left _ _))
      (fun τ hτ => hmem (l s) hls τ hτ) (fun τ hτ => by
        have hτD : (l s, τ) ∈ D := ⟨hls, hτ.1.le, hτ.2.le.trans (hsδ.trans_le (min_le_left _ _)).le⟩
        have h0D : (l s, (0 : ℝ)) ∈ D := ⟨hls, le_rfl, hs₀.le⟩
        have hdist : dist (l s, τ) (l s, (0 : ℝ)) < δ := by
          simp only [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos hτ.1, max_eq_right hτ.1.le]
          exact hτ.2.trans (hsδ.trans_le (min_le_right _ _))
        have huc := hδb (l s, τ) hτD (l s, 0) h0D hdist
        rw [Real.dist_eq] at huc
        have h0eq : pathJet3 K (v1 (l s, 0)) (v2 (l s, 0)) (v3 (l s, 0)) ξ 0 0 F (γ (l s, 0)) =
            pathJet3 K (B (l s)) (2 * M (l s)) (6 * N (l s)) ξ 0 0 F ((u₀ (l s), P.x0 t), 0) := by
          simp only [v1, v2, v3, γ, polyV1, polyV2, polyV3, boxPath, polyV, polyX]
          ring_nf
        rw [h0eq] at huc
        exact huc.le)
    rw [abs_div, abs_of_pos (pow_pos hspos 3), div_le_iff₀ (pow_pos hspos 3)]
    exact hpt
  exact tendsto_zero_of_abs_le_mul zero_le_one (fun ε hε => by
    filter_upwards [hbound ε hε] with s hs
    simpa using hs)
theorem boxPath_poly_taylor2_uniform
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {t ξ p h : ℝ}
    {F : ((ℝ × ℝ) × ℝ) → ℝ} (hF : ContDiffOn ℝ 3 F (boxT P E side t))
    (hξ : ξ ∈ layerDomain side) (hh : 0 < h)
    {u₀ B M N : ℝ → ℝ}
    (hcu : ContinuousOn u₀ (Icc (p - h) (p + h)))
    (hcB : ContinuousOn B (Icc (p - h) (p + h)))
    (hcM : ContinuousOn M (Icc (p - h) (p + h)))
    (hcN : ContinuousOn N (Icc (p - h) (p + h)))
    (hu : ∀ q ∈ Icc (p - h) (p + h), u₀ q ∈ Ioo P.stateLo P.stateHi)
    {l : ℝ → ℝ} (hl : Tendsto l (𝓝[>] (0 : ℝ)) (𝓝 p)) :
    Tendsto (fun s => (F (boxPath (polyV (u₀ (l s)) (B (l s)) (M (l s)) (N (l s)))
      (polyX (P.x0 t) ξ) s) -
      (F ((u₀ (l s), P.x0 t), 0) +
        s * pathJet1 (boxT P E side t) (B (l s)) ξ F ((u₀ (l s), P.x0 t), 0) +
        s ^ 2 * pathSecond (boxT P E side t) F ((u₀ (l s), P.x0 t), 0) ξ
          (B (l s)) (M (l s)))) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let Kp : Set ℝ := Icc (p - h) (p + h)
  let K := boxT P E side t
  have hK : UniqueDiffOn ℝ K := boxT_uniqueDiff i side t
  obtain ⟨s₀, hs₀, _, hmem⟩ :=
    boxPath_poly_mem_boxT i side hξ hh hcu hcB hcM hcN hu
  let D : Set (ℝ × ℝ) := Kp ×ˢ Icc 0 s₀
  let γ : ℝ × ℝ → (ℝ × ℝ) × ℝ := fun z =>
    boxPath (polyV (u₀ z.1) (B z.1) (M z.1) (N z.1)) (polyX (P.x0 t) ξ) z.2
  have hcγ : ContinuousOn γ D := by
    have hcu' : ContinuousOn (fun z : ℝ × ℝ => u₀ z.1) D := hcu.comp continuousOn_fst (fun _ hz => hz.1)
    have hcB' : ContinuousOn (fun z : ℝ × ℝ => B z.1) D := hcB.comp continuousOn_fst (fun _ hz => hz.1)
    have hcM' : ContinuousOn (fun z : ℝ × ℝ => M z.1) D := hcM.comp continuousOn_fst (fun _ hz => hz.1)
    have hcN' : ContinuousOn (fun z : ℝ × ℝ => N z.1) D := hcN.comp continuousOn_fst (fun _ hz => hz.1)
    have hV : ContinuousOn (fun z : ℝ × ℝ => polyV (u₀ z.1) (B z.1) (M z.1) (N z.1) z.2) D :=
      ((hcu'.add (continuousOn_snd.mul hcB')).add ((continuousOn_snd.pow 2).mul hcM')).add
        ((continuousOn_snd.pow 3).mul hcN')
    have hX : ContinuousOn (fun z : ℝ × ℝ => polyX (P.x0 t) ξ z.2) D :=
      continuousOn_const.add (continuousOn_snd.mul continuousOn_const)
    exact (hV.prodMk hX).prodMk continuousOn_snd
  have hmapγ : MapsTo γ D K := fun z hz => hmem z.1 hz.1 z.2 hz.2
  let v1 : ℝ × ℝ → ℝ := fun z => polyV1 (B z.1) (M z.1) (N z.1) z.2
  let v2 : ℝ × ℝ → ℝ := fun z => polyV2 (M z.1) (N z.1) z.2
  have hcv1 : ContinuousOn v1 D :=
    ((hcB.comp continuousOn_fst (fun _ hz => hz.1)).add
      ((continuousOn_const.mul continuousOn_snd).mul
        (hcM.comp continuousOn_fst (fun _ hz => hz.1)))).add
      ((continuousOn_const.mul (continuousOn_snd.pow 2)).mul
        (hcN.comp continuousOn_fst (fun _ hz => hz.1)))
  have hcv2 : ContinuousOn v2 D :=
    (continuousOn_const.mul (hcM.comp continuousOn_fst (fun _ hz => hz.1))).add
      ((continuousOn_const.mul continuousOn_snd).mul
        (hcN.comp continuousOn_fst (fun _ hz => hz.1)))
  have hcg2 := continuousOn_pathJet2_comp hK (hF.of_le (by norm_num)) hcγ hmapγ hcv1 hcv2 ξ
  have hDcomp : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have hUC := hDcomp.uniformContinuousOn_of_continuous hcg2
  rw [Metric.uniformContinuousOn_iff] at hUC
  have hbound : ∀ ε > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ),
      |(F (boxPath (polyV (u₀ (l s)) (B (l s)) (M (l s)) (N (l s))) (polyX (P.x0 t) ξ) s) -
        (F ((u₀ (l s), P.x0 t), 0) +
          s * pathJet1 K (B (l s)) ξ F ((u₀ (l s), P.x0 t), 0) +
          s ^ 2 * pathSecond K F ((u₀ (l s), P.x0 t), 0) ξ (B (l s)) (M (l s)))) / s ^ 2| ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ, hδb⟩ := hUC ε hε
    have hlKp : ∀ᶠ s in 𝓝[>] (0 : ℝ), l s ∈ Kp :=
      hl.eventually (Icc_mem_nhds (by linarith) (by linarith))
    have hsmin : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < min s₀ δ :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds (lt_min hs₀ hδ))
    filter_upwards [self_mem_nhdsWithin, hlKp, hsmin] with s hs hls hsδ
    have hspos : 0 < s := hs
    have hpt := poly_taylor2_at i side t hF hspos (hsδ.trans_le (min_le_left _ _))
      (fun τ hτ => hmem (l s) hls τ hτ) (fun τ hτ => by
        have hτD : (l s, τ) ∈ D := ⟨hls, hτ.1.le, hτ.2.le.trans (hsδ.trans_le (min_le_left _ _)).le⟩
        have h0D : (l s, (0 : ℝ)) ∈ D := ⟨hls, le_rfl, hs₀.le⟩
        have hdist : dist (l s, τ) (l s, (0 : ℝ)) < δ := by
          simp only [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos hτ.1, max_eq_right hτ.1.le]
          exact hτ.2.trans (hsδ.trans_le (min_le_right _ _))
        have huc := hδb (l s, τ) hτD (l s, 0) h0D hdist
        rw [Real.dist_eq] at huc
        have h0eq : pathJet2 K (v1 (l s, 0)) (v2 (l s, 0)) ξ 0 F (γ (l s, 0)) =
            pathJet2 K (B (l s)) (2 * M (l s)) ξ 0 F ((u₀ (l s), P.x0 t), 0) := by
          simp only [v1, v2, γ, polyV1, polyV2, boxPath, polyV, polyX]
          ring_nf
        rw [h0eq] at huc
        exact huc.le)
    rw [abs_div, abs_of_pos (sq_pos_of_pos hspos), div_le_iff₀ (sq_pos_of_pos hspos)]
    exact hpt
  exact tendsto_zero_of_abs_le_mul zero_le_one (fun ε hε => by
    filter_upwards [hbound ε hε] with s hs
    simpa using hs)
theorem boxPath_peano_transfer_uniform3
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {t ξ p h : ℝ}
    {F : ((ℝ × ℝ) × ℝ) → ℝ} (hF : ContDiffOn ℝ 4 F (boxT P E side t))
    (hξ : ξ ∈ layerDomain side) (hh : 0 < h)
    {u₀ B M N : ℝ → ℝ}
    (hcu : ContinuousOn u₀ (Icc (p - h) (p + h)))
    (hcB : ContinuousOn B (Icc (p - h) (p + h)))
    (hcM : ContinuousOn M (Icc (p - h) (p + h)))
    (hcN : ContinuousOn N (Icc (p - h) (p + h)))
    (hu : ∀ q ∈ Icc (p - h) (p + h), u₀ q ∈ Ioo P.stateLo P.stateHi)
    {l : ℝ → ℝ} (hl : Tendsto l (𝓝[>] (0 : ℝ)) (𝓝 p))
    {V : ℝ → ℝ}
    (hVbox : ∀ᶠ s in 𝓝[>] (0 : ℝ), boxPath V (polyX (P.x0 t) ξ) s ∈ boxT P E side t)
    (hV : Tendsto (fun s => (V s - polyV (u₀ (l s)) (B (l s)) (M (l s)) (N (l s)) s) / s ^ 3)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun s => (F (boxPath V (polyX (P.x0 t) ξ) s) -
      pathTaylor (boxT P E side t) F ((u₀ (l s), P.x0 t), 0) ξ
        (B (l s)) (M (l s)) (N (l s)) s) / s ^ 3)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let K := boxT P E side t
  have hK : UniqueDiffOn ℝ K := boxT_uniqueDiff i side t
  have hKc : IsCompact K := (isCompact_Icc.prod (by cases side <;> exact isCompact_Icc)).prod isCompact_Icc
  have hKconv : Convex ℝ K := (convex_Icc _ _).prod (sideInterval_convex (P := P) side t) |>.prod (convex_Icc _ _)
  obtain ⟨C, hC⟩ := exists_box_fderiv_bound (hF.of_le (by norm_num)) hK hKc
  obtain ⟨s₀, hs₀, _, hmem⟩ := boxPath_poly_mem_boxT i side hξ hh hcu hcB hcM hcN hu
  have hlKp : ∀ᶠ s in 𝓝[>] (0 : ℝ), l s ∈ Icc (p - h) (p + h) :=
    hl.eventually (Icc_mem_nhds (by linarith) (by linarith))
  have hs0ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Icc (0 : ℝ) s₀ := by
    filter_upwards [self_mem_nhdsWithin, (tendsto_id.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds hs₀)] with s hs1 hs2
    exact ⟨(show 0 < s from hs1).le, hs2.le⟩
  have hpoly : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      boxPath (polyV (u₀ (l s)) (B (l s)) (M (l s)) (N (l s))) (polyX (P.x0 t) ξ) s ∈ K := by
    filter_upwards [hlKp, hs0ev] with s hls hs0'
    exact hmem (l s) hls s hs0'
  have hLip : Tendsto (fun s => (F (boxPath V (polyX (P.x0 t) ξ) s) -
      F (boxPath (polyV (u₀ (l s)) (B (l s)) (M (l s)) (N (l s))) (polyX (P.x0 t) ξ) s)) / s ^ 3)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hlim : Tendsto (fun s => C * |(V s - polyV (u₀ (l s)) (B (l s)) (M (l s)) (N (l s)) s) / s ^ 3|)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hV.abs.const_mul C
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    refine squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) ?_ hlim
    filter_upwards [hVbox, hpoly, self_mem_nhdsWithin] with s hVs hUs hsp
    have hsp' : 0 < s := hsp
    have hnorm : ‖boxPath (polyV (u₀ (l s)) (B (l s)) (M (l s)) (N (l s))) (polyX (P.x0 t) ξ) s -
        boxPath V (polyX (P.x0 t) ξ) s‖ =
        |V s - polyV (u₀ (l s)) (B (l s)) (M (l s)) (N (l s)) s| := by
      rw [boxPath_sub_norm]
      exact abs_sub_comm _ _
    have hF1 : ContDiffOn ℝ 1 F K := hF.of_le (by norm_num)
    have hmean := hKconv.norm_image_sub_le_of_norm_fderivWithin_le
      (hF1.differentiableOn (by norm_num)) hC hVs hUs
    rw [Real.norm_eq_abs, hnorm, abs_sub_comm] at hmean
    simp only [abs_div, abs_of_pos (pow_pos hsp' 3)]
    calc |F (boxPath V (polyX (P.x0 t) ξ) s) -
            F (boxPath (polyV (u₀ (l s)) (B (l s)) (M (l s)) (N (l s))) (polyX (P.x0 t) ξ) s)| / s ^ 3
        ≤ (C * |V s - polyV (u₀ (l s)) (B (l s)) (M (l s)) (N (l s)) s|) / s ^ 3 :=
          div_le_div_of_nonneg_right hmean (pow_pos hsp' 3).le
      _ = C * (|V s - polyV (u₀ (l s)) (B (l s)) (M (l s)) (N (l s)) s| / s ^ 3) := by ring
  have hp := boxPath_poly_taylor3_uniform i side hF hξ hh hcu hcB hcM hcN hu hl
  have hsum : Tendsto (fun s =>
      (F (boxPath V (polyX (P.x0 t) ξ) s) -
        F (boxPath (polyV (u₀ (l s)) (B (l s)) (M (l s)) (N (l s))) (polyX (P.x0 t) ξ) s)) / s ^ 3 +
      (F (boxPath (polyV (u₀ (l s)) (B (l s)) (M (l s)) (N (l s))) (polyX (P.x0 t) ξ) s) -
        pathTaylor K F ((u₀ (l s), P.x0 t), 0) ξ (B (l s)) (M (l s)) (N (l s)) s) / s ^ 3)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hLip.add hp
  refine hsum.congr' ?_
  filter_upwards [eventually_ne_zero_gt] with s hs
  field_simp
  ring
theorem boxPath_peano_transfer_uniform2
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {t ξ p h : ℝ}
    {F : ((ℝ × ℝ) × ℝ) → ℝ} (hF : ContDiffOn ℝ 3 F (boxT P E side t))
    (hξ : ξ ∈ layerDomain side) (hh : 0 < h)
    {u₀ B M N : ℝ → ℝ}
    (hcu : ContinuousOn u₀ (Icc (p - h) (p + h)))
    (hcB : ContinuousOn B (Icc (p - h) (p + h)))
    (hcM : ContinuousOn M (Icc (p - h) (p + h)))
    (hcN : ContinuousOn N (Icc (p - h) (p + h)))
    (hu : ∀ q ∈ Icc (p - h) (p + h), u₀ q ∈ Ioo P.stateLo P.stateHi)
    {l : ℝ → ℝ} (hl : Tendsto l (𝓝[>] (0 : ℝ)) (𝓝 p))
    {V : ℝ → ℝ}
    (hVbox : ∀ᶠ s in 𝓝[>] (0 : ℝ), boxPath V (polyX (P.x0 t) ξ) s ∈ boxT P E side t)
    (hV : Tendsto (fun s => (V s - polyV (u₀ (l s)) (B (l s)) (M (l s)) (N (l s)) s) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun s => (F (boxPath V (polyX (P.x0 t) ξ) s) -
      (F ((u₀ (l s), P.x0 t), 0) +
        s * pathJet1 (boxT P E side t) (B (l s)) ξ F ((u₀ (l s), P.x0 t), 0) +
        s ^ 2 * pathSecond (boxT P E side t) F ((u₀ (l s), P.x0 t), 0) ξ
          (B (l s)) (M (l s)))) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let K := boxT P E side t
  have hK : UniqueDiffOn ℝ K := boxT_uniqueDiff i side t
  have hKc : IsCompact K := (isCompact_Icc.prod (by cases side <;> exact isCompact_Icc)).prod isCompact_Icc
  have hKconv : Convex ℝ K := (convex_Icc _ _).prod (sideInterval_convex (P := P) side t) |>.prod (convex_Icc _ _)
  obtain ⟨C, hC⟩ := exists_box_fderiv_bound (hF.of_le (by norm_num)) hK hKc
  obtain ⟨s₀, hs₀, _, hmem⟩ := boxPath_poly_mem_boxT i side hξ hh hcu hcB hcM hcN hu
  have hlKp : ∀ᶠ s in 𝓝[>] (0 : ℝ), l s ∈ Icc (p - h) (p + h) :=
    hl.eventually (Icc_mem_nhds (by linarith) (by linarith))
  have hs0ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Icc (0 : ℝ) s₀ := by
    filter_upwards [self_mem_nhdsWithin, (tendsto_id.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds hs₀)] with s hs1 hs2
    exact ⟨(show 0 < s from hs1).le, hs2.le⟩
  have hpoly : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      boxPath (polyV (u₀ (l s)) (B (l s)) (M (l s)) (N (l s))) (polyX (P.x0 t) ξ) s ∈ K := by
    filter_upwards [hlKp, hs0ev] with s hls hs0'
    exact hmem (l s) hls s hs0'
  have hLip : Tendsto (fun s => (F (boxPath V (polyX (P.x0 t) ξ) s) -
      F (boxPath (polyV (u₀ (l s)) (B (l s)) (M (l s)) (N (l s))) (polyX (P.x0 t) ξ) s)) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hlim : Tendsto (fun s => C * |(V s - polyV (u₀ (l s)) (B (l s)) (M (l s)) (N (l s)) s) / s ^ 2|)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hV.abs.const_mul C
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    refine squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) ?_ hlim
    filter_upwards [hVbox, hpoly, self_mem_nhdsWithin] with s hVs hUs hsp
    have hsp' : 0 < s := hsp
    have hnorm : ‖boxPath (polyV (u₀ (l s)) (B (l s)) (M (l s)) (N (l s))) (polyX (P.x0 t) ξ) s -
        boxPath V (polyX (P.x0 t) ξ) s‖ =
        |V s - polyV (u₀ (l s)) (B (l s)) (M (l s)) (N (l s)) s| := by
      rw [boxPath_sub_norm]
      exact abs_sub_comm _ _
    have hF1 : ContDiffOn ℝ 1 F K := hF.of_le (by norm_num)
    have hmean := hKconv.norm_image_sub_le_of_norm_fderivWithin_le
      (hF1.differentiableOn (by norm_num)) hC hVs hUs
    rw [Real.norm_eq_abs, hnorm, abs_sub_comm] at hmean
    simp only [abs_div, abs_of_pos (pow_pos hsp' 2)]
    calc |F (boxPath V (polyX (P.x0 t) ξ) s) -
            F (boxPath (polyV (u₀ (l s)) (B (l s)) (M (l s)) (N (l s))) (polyX (P.x0 t) ξ) s)| / s ^ 2
        ≤ (C * |V s - polyV (u₀ (l s)) (B (l s)) (M (l s)) (N (l s)) s|) / s ^ 2 :=
          div_le_div_of_nonneg_right hmean (pow_pos hsp' 2).le
      _ = C * (|V s - polyV (u₀ (l s)) (B (l s)) (M (l s)) (N (l s)) s| / s ^ 2) := by ring
  have hp := boxPath_poly_taylor2_uniform i side hF hξ hh hcu hcB hcM hcN hu hl
  have hsum : Tendsto (fun s =>
      (F (boxPath V (polyX (P.x0 t) ξ) s) -
        F (boxPath (polyV (u₀ (l s)) (B (l s)) (M (l s)) (N (l s))) (polyX (P.x0 t) ξ) s)) / s ^ 2 +
      (F (boxPath (polyV (u₀ (l s)) (B (l s)) (M (l s)) (N (l s))) (polyX (P.x0 t) ξ) s) -
        (F ((u₀ (l s), P.x0 t), 0) +
          s * pathJet1 K (B (l s)) ξ F ((u₀ (l s), P.x0 t), 0) +
          s ^ 2 * pathSecond K F ((u₀ (l s), P.x0 t), 0) ξ (B (l s)) (M (l s)))) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hLip.add hp
  refine hsum.congr' ?_
  filter_upwards [eventually_ne_zero_gt] with s hs
  field_simp
  ring
theorem q1FixedBase_sub_polyV_indep (D : Pieces) (side : Side) (σ s ξ t q p : ℝ) :
    let e := outer φm φp side (P.x0 t) t
    let h := sideDx P side (outer φm φp side) t (P.x0 t)
    let j := sideDx2 P side (outer φm φp side) t (P.x0 t)
    let j3 := derivWithin (sideDx2 P side (outer φm φp side) t) (sideInterval P side t) (P.x0 t)
    let w := regular1 P φm φp E side (P.x0 t) t
    let z := sideDx P side (regular1 P φm φp E side) t (P.x0 t)
    let z2 := sideDx2 P side (regular1 P φm φp E side) t (P.x0 t)
    let v := D.outer2 side (P.x0 t) t
    let m := D.mu side (P.x0 t) t
    let vx := sideDx P side (D.outer2 side) t (P.x0 t) + σ * sideDx P side (D.mu side) t (P.x0 t)
    let B3 := ξ * vx + (1 / 2 : ℝ) * ξ ^ 2 * z2 + (1 / 6 : ℝ) * ξ ^ 3 * j3
    q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E) D side σ s ξ t q -
      polyV (e + D.Q0 side ξ t q) (ξ * h + w + D.Q1 side ξ t q)
        ((2 : ℝ)⁻¹ * ξ ^ 2 * j + ξ * z + v + σ * m + (D.Q2 side ξ t q + σ * D.q0 side ξ t q)) B3 s =
    q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E) D side σ s ξ t p -
      polyV (e + D.Q0 side ξ t p) (ξ * h + w + D.Q1 side ξ t p)
        ((2 : ℝ)⁻¹ * ξ ^ 2 * j + ξ * z + v + σ * m + (D.Q2 side ξ t p + σ * D.q0 side ξ t p)) B3 s := by
  simp only [q1FixedBase, outerBarrierBase, regPoly, polyV]
  ring
end Rev128SecondOrderBarrier
