import SingularPerturbation.SecondOrder.Rev128SecQ0Barrier

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical
open DiplomPhysical.Pullback
open ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def gSm (u : ℝ) : ℝ := 6 * u ^ 5 - 15 * u ^ 4 + 10 * u ^ 3
noncomputable def gSmD (u : ℝ) : ℝ := 30 * u ^ 4 - 60 * u ^ 3 + 30 * u ^ 2
noncomputable def gSmDD (u : ℝ) : ℝ := 120 * u ^ 3 - 180 * u ^ 2 + 60 * u
theorem gSm_zero : gSm 0 = 0 := by
  norm_num [gSm]
theorem gSm_one : gSm 1 = 1 := by
  simp [gSm]
  norm_num
theorem gSmD_zero : gSmD 0 = 0 := by
  norm_num [gSmD]
theorem gSmD_one : gSmD 1 = 0 := by
  simp [gSmD]
  norm_num
theorem gSmDD_zero : gSmDD 0 = 0 := by
  norm_num [gSmDD]
theorem gSmDD_one : gSmDD 1 = 0 := by
  simp [gSmDD]
  norm_num
theorem gSm_hasDerivAt (u : ℝ) : HasDerivAt gSm (gSmD u) u := by
  have h5 : HasDerivAt (fun v : ℝ => v ^ 5) (5 * u ^ 4) u := by
    simpa using hasDerivAt_pow 5 u
  have h4 : HasDerivAt (fun v : ℝ => v ^ 4) (4 * u ^ 3) u := by
    simpa using hasDerivAt_pow 4 u
  have h3 : HasDerivAt (fun v : ℝ => v ^ 3) (3 * u ^ 2) u := by
    simpa using hasDerivAt_pow 3 u
  have h := (((h5.const_mul 6).sub (h4.const_mul 15)).add (h3.const_mul 10))
  have hfun : gSm = fun v : ℝ => 6 * v ^ 5 - 15 * v ^ 4 + 10 * v ^ 3 := rfl
  rw [hfun]
  convert h using 1
  simp only [gSmD]
  ring
theorem gSmD_hasDerivAt (u : ℝ) : HasDerivAt gSmD (gSmDD u) u := by
  have h4 : HasDerivAt (fun v : ℝ => v ^ 4) (4 * u ^ 3) u := by
    simpa using hasDerivAt_pow 4 u
  have h3 : HasDerivAt (fun v : ℝ => v ^ 3) (3 * u ^ 2) u := by
    simpa using hasDerivAt_pow 3 u
  have h2 : HasDerivAt (fun v : ℝ => v ^ 2) (2 * u ^ 1) u := by
    simpa using hasDerivAt_pow 2 u
  have h := (((h4.const_mul 30).sub (h3.const_mul 60)).add (h2.const_mul 30))
  have hfun : gSmD = fun v : ℝ => 30 * v ^ 4 - 60 * v ^ 3 + 30 * v ^ 2 := rfl
  rw [hfun]
  convert h using 1
  simp only [gSmDD]
  ring
theorem gSm_continuous : Continuous gSm := by
  unfold gSm
  fun_prop
theorem gSmD_continuous : Continuous gSmD := by
  unfold gSmD
  fun_prop
theorem gSmDD_continuous : Continuous gSmDD := by
  unfold gSmDD
  fun_prop
noncomputable def clamp01 (u : ℝ) : ℝ := max 0 (min 1 u)
theorem clamp01_of_nonpos {u : ℝ} (hu : u ≤ 0) : clamp01 u = 0 := by
  simp only [clamp01]
  rw [min_eq_right (by linarith : u ≤ 1), max_eq_left hu]
theorem clamp01_of_mem {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : clamp01 u = u := by
  simp only [clamp01]
  rw [min_eq_right h1, max_eq_right h0]
theorem clamp01_of_one_le {u : ℝ} (hu : 1 ≤ u) : clamp01 u = 1 := by
  simp only [clamp01]
  rw [min_eq_left hu, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
theorem clamp01_mem (u : ℝ) : clamp01 u ∈ Icc (0 : ℝ) 1 := by
  simp only [clamp01, mem_Icc]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
theorem clamp01_continuous : Continuous clamp01 := by
  unfold clamp01
  fun_prop
noncomputable def Gsm (d k : ℝ) (s : ℝ) : ℝ := gSm (clamp01 ((s - d) / k))
noncomputable def GsmD (d k : ℝ) (s : ℝ) : ℝ := gSmD (clamp01 ((s - d) / k)) / k
noncomputable def GsmDD (d k : ℝ) (s : ℝ) : ℝ := gSmDD (clamp01 ((s - d) / k)) / k ^ 2
theorem Gsm_eq_zero_of_le {k : ℝ} (hk : 0 < k) {d y : ℝ} (hy : y ≤ d) : Gsm d k y = 0 := by
  show gSm (clamp01 ((y - d) / k)) = 0
  rw [clamp01_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hk.le), gSm_zero]
theorem Gsm_eq_one_of_le {k : ℝ} (hk : 0 < k) {d y : ℝ} (hy : d + k ≤ y) : Gsm d k y = 1 := by
  show gSm (clamp01 ((y - d) / k)) = 1
  rw [clamp01_of_one_le (by rw [le_div_iff₀ hk]; linarith), gSm_one]
theorem Gsm_mem {k : ℝ} (_hk : 0 < k) (d s : ℝ) : Gsm d k s ∈ Icc (0 : ℝ) 1 := by
  have hcl := clamp01_mem ((s - d) / k)
  have h1 : 0 ≤ gSm (clamp01 ((s - d) / k)) := by
    have hfac : gSm (clamp01 ((s - d) / k))
        = (clamp01 ((s - d) / k)) ^ 3
          * (6 * (clamp01 ((s - d) / k)) ^ 2 - 15 * (clamp01 ((s - d) / k)) + 10) := by
      simp only [gSm]
      ring
    have hq : 0 < 6 * (clamp01 ((s - d) / k)) ^ 2 - 15 * (clamp01 ((s - d) / k)) + 10 := by
      nlinarith [sq_nonneg (clamp01 ((s - d) / k) - 5 / 4)]
    have hc : 0 ≤ (clamp01 ((s - d) / k)) ^ 3 := by
      have h0 : 0 ≤ clamp01 ((s - d) / k) := hcl.1
      positivity
    rw [hfac]
    exact mul_nonneg hc hq.le
  have h2 : gSm (clamp01 ((s - d) / k)) ≤ 1 := by
    have hfac : 1 - gSm (clamp01 ((s - d) / k))
        = (1 - clamp01 ((s - d) / k)) ^ 3
          * (1 + 3 * clamp01 ((s - d) / k) + 6 * (clamp01 ((s - d) / k)) ^ 2) := by
      simp only [gSm]
      ring
    have hq : 0 ≤ 1 + 3 * clamp01 ((s - d) / k) + 6 * (clamp01 ((s - d) / k)) ^ 2 := by
      nlinarith [hcl.1, sq_nonneg (clamp01 ((s - d) / k))]
    have hc : 0 ≤ (1 - clamp01 ((s - d) / k)) ^ 3 := by
      have : 0 ≤ 1 - clamp01 ((s - d) / k) := by linarith [hcl.2]
      positivity
    have := mul_nonneg hc hq
    linarith [hfac ▸ this]
  exact ⟨h1, h2⟩
theorem hasDerivWithinAt_zero_of_eq_const_left {f : ℝ → ℝ} {x c : ℝ}
    (h : ∀ y ≤ x, f y = c) : HasDerivWithinAt f 0 (Iic x) x :=
  (hasDerivWithinAt_const (x := x) (s := Iic x) (c := c)).congr
    (fun y hy => h y hy) (h x le_rfl)
theorem hasDerivWithinAt_zero_of_eq_const_right {f : ℝ → ℝ} {x c : ℝ}
    (h : ∀ y, x ≤ y → f y = c) : HasDerivWithinAt f 0 (Ici x) x :=
  (hasDerivWithinAt_const (x := x) (s := Ici x) (c := c)).congr
    (fun y hy => h y hy) (h x le_rfl)
theorem hasDerivAt_of_derivWithin_le_ge {f : ℝ → ℝ} {x c : ℝ}
    (hle : HasDerivWithinAt f c (Iic x) x) (hge : HasDerivWithinAt f c (Ici x) x) :
    HasDerivAt f c x := by
  have hu : HasDerivWithinAt f c (Iic x ∪ Ici x) x := hle.union hge
  have hset : (Iic x ∪ Ici x : Set ℝ) = univ := by
    ext y
    simp only [mem_union, mem_Iic, mem_Ici, mem_univ, iff_true]
    exact le_total y x
  rw [hset] at hu
  simpa using hu.hasDerivAt (Filter.univ_mem)
theorem clamped_hasDerivAt {Φ Φ' : ℝ → ℝ} {k d : ℝ} (hk : 0 < k)
    (hΦ : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt Φ (Φ' u) u)
    (h0 : Φ' 0 = 0) (h1 : Φ' 1 = 0) (s : ℝ) :
    HasDerivAt (fun y => Φ (clamp01 ((y - d) / k))) (Φ' (clamp01 ((s - d) / k)) / k) s := by
  have hkey : ∀ y : ℝ, y ≤ d → clamp01 ((y - d) / k) = 0 := fun y hy =>
    clamp01_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hk.le)
  have hkey2 : ∀ y : ℝ, d + k ≤ y → clamp01 ((y - d) / k) = 1 := fun y hy =>
    clamp01_of_one_le (by rw [le_div_iff₀ hk]; linarith)
  have hkey3 : ∀ y : ℝ, d ≤ y → y ≤ d + k → clamp01 ((y - d) / k) = (y - d) / k :=
    fun y h1' h2' => clamp01_of_mem (div_nonneg (by linarith) hk.le)
      (by rw [div_le_one hk]; linarith)
  rcases lt_trichotomy s d with hlt | heq | hgt
  · have hval : Φ' (clamp01 ((s - d) / k)) / k = 0 := by
      rw [hkey s hlt.le, h0]
      simp
    rw [hval]
    refine (hasDerivAt_const (x := s) (c := Φ 0)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with y hy
    show Φ (clamp01 ((y - d) / k)) = Φ 0
    rw [hkey y hy.le]
  · rw [heq]
    have hval : Φ' (clamp01 ((d - d) / k)) / k = 0 := by
      rw [hkey d le_rfl, h0]
      simp
    rw [hval]
    refine hasDerivAt_of_derivWithin_le_ge ?_ ?_
    · exact hasDerivWithinAt_zero_of_eq_const_left (c := Φ 0) (fun y hy => by
        show Φ (clamp01 ((y - d) / k)) = Φ 0
        rw [hkey y hy])
    · have hsmooth : HasDerivAt (fun y => Φ ((y - d) / k)) 0 d := by
        have hinner : HasDerivAt (fun y : ℝ => (y - d) / k) (1 / k) d := by
          have h1' : HasDerivAt (fun y : ℝ => y - d) 1 d := (hasDerivAt_id d).sub_const d
          simpa using h1'.div_const k
        have hu : (d - d) / k ∈ Icc (0 : ℝ) 1 := by
          rw [show (d - d) / k = 0 from by ring]
          exact ⟨le_rfl, by norm_num⟩
        have h := (hΦ ((d - d) / k) hu).comp d hinner
        rw [show (d - d) / k = 0 from by ring, h0] at h
        simpa only [Function.comp_def, zero_mul, mul_one] using h
      have hev : ∀ᶠ y in 𝓝[≥] d, Φ (clamp01 ((y - d) / k)) = Φ ((y - d) / k) := by
        filter_upwards [self_mem_nhdsWithin (s := Ici d) (a := d),
          nhdsWithin_le_nhds (Iic_mem_nhds (show d < d + k by linarith))] with y hy hmem
        show Φ (clamp01 ((y - d) / k)) = Φ ((y - d) / k)
        rw [hkey3 y hy hmem]
      have hxd : Φ (clamp01 ((d - d) / k)) = Φ ((d - d) / k) := by
        show Φ (clamp01 ((d - d) / k)) = Φ ((d - d) / k)
        rw [hkey3 d le_rfl (by linarith)]
      exact (hsmooth.hasDerivWithinAt).congr_of_eventuallyEq hev hxd
  · rcases lt_trichotomy s (d + k) with hlt2 | heq2 | hgt2
    · have hval : Φ' (clamp01 ((s - d) / k)) / k = Φ' ((s - d) / k) * (1 / k) := by
        rw [hkey3 s hgt.le hlt2.le]
        ring
      rw [hval]
      have hinner : HasDerivAt (fun y : ℝ => (y - d) / k) (1 / k) s := by
        have h1' : HasDerivAt (fun y : ℝ => y - d) 1 s := (hasDerivAt_id s).sub_const d
        simpa using h1'.div_const k
      have hu : (s - d) / k ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) hk.le, by rw [div_le_one hk]; linarith⟩
      refine ((hΦ ((s - d) / k) hu).comp s hinner).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hgt hlt2] with y hy
      show Φ (clamp01 ((y - d) / k)) = Φ ((y - d) / k)
      rw [hkey3 y hy.1.le hy.2.le]
    · rw [heq2]
      have hone : ((d + k) - d) / k = 1 := by
        rw [add_sub_cancel_left, div_self (ne_of_gt hk)]
      have hval : Φ' (clamp01 (((d + k) - d) / k)) / k = 0 := by
        rw [hone, clamp01_of_one_le le_rfl, h1]
        simp
      rw [hval]
      refine hasDerivAt_of_derivWithin_le_ge ?_ ?_
      · have hsmooth : HasDerivAt (fun y => Φ ((y - d) / k)) 0 (d + k) := by
          have hinner : HasDerivAt (fun y : ℝ => (y - d) / k) (1 / k) (d + k) := by
            have h1' : HasDerivAt (fun y : ℝ => y - d) 1 (d + k) :=
              (hasDerivAt_id (d + k)).sub_const d
            simpa using h1'.div_const k
          have hu : (((d + k) - d) / k) ∈ Icc (0 : ℝ) 1 := by
            rw [hone]
            exact ⟨by norm_num, le_rfl⟩
          have h := (hΦ (((d + k) - d) / k) hu).comp (d + k) hinner
          rw [hone, h1] at h
          simpa only [Function.comp_def, zero_mul, mul_one] using h
        have hev : ∀ᶠ y in 𝓝[≤] (d + k), Φ (clamp01 ((y - d) / k)) = Φ ((y - d) / k) := by
          filter_upwards [self_mem_nhdsWithin (s := Iic (d + k)) (a := d + k),
            nhdsWithin_le_nhds (Ioi_mem_nhds (show d < d + k by linarith))] with y hy hmem
          show Φ (clamp01 ((y - d) / k)) = Φ ((y - d) / k)
          rw [hkey3 y hmem.le hy]
        have hxd : Φ (clamp01 (((d + k) - d) / k)) = Φ (((d + k) - d) / k) := by
          rw [hone, clamp01_of_one_le le_rfl]
        exact (hsmooth.hasDerivWithinAt).congr_of_eventuallyEq hev hxd
      · exact hasDerivWithinAt_zero_of_eq_const_right (c := Φ 1) (fun y hy => by
          show Φ (clamp01 ((y - d) / k)) = Φ 1
          rw [hkey2 y hy])
    · have hval : Φ' (clamp01 ((s - d) / k)) / k = 0 := by
        rw [hkey2 s hgt2.le, h1]
        simp
      rw [hval]
      refine (hasDerivAt_const (x := s) (c := Φ 1)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt2] with y hy
      show Φ (clamp01 ((y - d) / k)) = Φ 1
      rw [hkey2 y hy.le]
theorem Gsm_hasDerivAt {k : ℝ} (hk : 0 < k) (d s : ℝ) :
    HasDerivAt (Gsm d k) (GsmD d k s) s :=
  clamped_hasDerivAt (Φ := gSm) (Φ' := gSmD) (d := d) hk (fun u _ => gSm_hasDerivAt u)
    gSmD_zero gSmD_one s
theorem GsmD_hasDerivAt {k : ℝ} (hk : 0 < k) (d s : ℝ) :
    HasDerivAt (GsmD d k) (GsmDD d k s) s := by
  have h := clamped_hasDerivAt (Φ := gSmD) (Φ' := gSmDD) (d := d) hk
    (fun u _ => gSmD_hasDerivAt u) gSmDD_zero gSmDD_one s
  have hdiv := h.div_const k
  have hval : (gSmDD (clamp01 ((s - d) / k)) / k) / k
      = gSmDD (clamp01 ((s - d) / k)) / k ^ 2 := by ring
  rw [hval] at hdiv
  exact hdiv
theorem GsmD_eq_zero_of_le {k : ℝ} (hk : 0 < k) {d y : ℝ} (hy : y ≤ d) : GsmD d k y = 0 := by
  show gSmD (clamp01 ((y - d) / k)) / k = 0
  rw [clamp01_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hk.le), gSmD_zero]
  simp
theorem abs_GsmD_le {k : ℝ} (hk : 0 < k) (d s : ℝ) : |GsmD d k s| ≤ 30 / k := by
  have hcl := clamp01_mem ((s - d) / k)
  have hfac : gSmD (clamp01 ((s - d) / k))
      = 30 * (clamp01 ((s - d) / k)) ^ 2 * (1 - clamp01 ((s - d) / k)) ^ 2 := by
    simp only [gSmD]
    ring
  have hnn : 0 ≤ 30 * (clamp01 ((s - d) / k)) ^ 2 * (1 - clamp01 ((s - d) / k)) ^ 2 := by
    have : 0 ≤ 1 - clamp01 ((s - d) / k) := by linarith [hcl.2]
    positivity
  show |gSmD (clamp01 ((s - d) / k)) / k| ≤ 30 / k
  have hb : |gSmD (clamp01 ((s - d) / k))| ≤ 30 := by
    rw [hfac, abs_of_nonneg hnn]
    have hu2 : (clamp01 ((s - d) / k)) ^ 2 ≤ 1 := by nlinarith [hcl.1, hcl.2]
    have h1u : (1 - clamp01 ((s - d) / k)) ^ 2 ≤ 1 := by nlinarith [hcl.1, hcl.2]
    have hprod : (clamp01 ((s - d) / k)) ^ 2 * (1 - clamp01 ((s - d) / k)) ^ 2 ≤ 1 := by
      have h := mul_le_mul hu2 h1u (sq_nonneg (1 - clamp01 ((s - d) / k)))
        (by norm_num : (0:ℝ) ≤ 1)
      simpa using h
    nlinarith [hprod]
  rw [abs_div, abs_of_pos hk]
  exact div_le_div_of_nonneg_right hb hk.le
theorem abs_GsmDD_le {k : ℝ} (hk : 0 < k) (d s : ℝ) : |GsmDD d k s| ≤ 360 / k ^ 2 := by
  have hcl := clamp01_mem ((s - d) / k)
  have hfac : gSmDD (clamp01 ((s - d) / k))
      = 60 * clamp01 ((s - d) / k)
        * (2 * (clamp01 ((s - d) / k)) ^ 2 - 3 * clamp01 ((s - d) / k) + 1) := by
    simp only [gSmDD]
    ring
  have hb1 : |clamp01 ((s - d) / k)| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith [hcl.1], hcl.2⟩
  have hb2 : |2 * (clamp01 ((s - d) / k)) ^ 2 - 3 * clamp01 ((s - d) / k) + 1| ≤ 6 := by
    have h3 : (clamp01 ((s - d) / k)) ^ 2 ≤ 1 := by nlinarith [hcl.1, hcl.2]
    rw [abs_le]
    constructor <;> nlinarith [hcl.1, hcl.2, h3]
  have hb : |gSmDD (clamp01 ((s - d) / k))| ≤ 360 := by
    rw [hfac, abs_mul, abs_mul]
    have h60 : |(60 : ℝ)| = 60 := by norm_num
    rw [h60]
    nlinarith [abs_nonneg (clamp01 ((s - d) / k)),
      abs_nonneg (2 * (clamp01 ((s - d) / k)) ^ 2 - 3 * clamp01 ((s - d) / k) + 1),
      mul_le_mul hb1 hb2 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)]
  show |gSmDD (clamp01 ((s - d) / k)) / k ^ 2| ≤ 360 / k ^ 2
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < k ^ 2)]
  exact div_le_div_of_nonneg_right hb (by positivity)
theorem Gsm_continuous {k : ℝ} (d : ℝ) : Continuous (Gsm d k) := by
  have h : Gsm d k = fun s => gSm (clamp01 ((s - d) / k)) := rfl
  rw [h]
  exact gSm_continuous.comp (clamp01_continuous.comp
    ((continuous_id.sub continuous_const).div_const k))
theorem GsmD_continuous {k : ℝ} (d : ℝ) : Continuous (GsmD d k) := by
  have h : GsmD d k = fun s => gSmD (clamp01 ((s - d) / k)) / k := rfl
  rw [h]
  exact (gSmD_continuous.comp (clamp01_continuous.comp
    ((continuous_id.sub continuous_const).div_const k))).div_const k
theorem GsmDD_continuous {k : ℝ} (d : ℝ) : Continuous (GsmDD d k) := by
  have h : GsmDD d k = fun s => gSmDD (clamp01 ((s - d) / k)) / k ^ 2 := rfl
  rw [h]
  exact (gSmDD_continuous.comp (clamp01_continuous.comp
    ((continuous_id.sub continuous_const).div_const k))).div_const (k ^ 2)
noncomputable def chiCore (d k : ℝ) (s : ℝ) : ℝ := 1 - Gsm d k s - Gsm d k (-s)
noncomputable def chiCoreD (d k : ℝ) (s : ℝ) : ℝ := -GsmD d k s + GsmD d k (-s)
noncomputable def chiCoreDD (d k : ℝ) (s : ℝ) : ℝ := -GsmDD d k s - GsmDD d k (-s)
theorem chiCore_hasDerivAt {k : ℝ} (hk : 0 < k) (d s : ℝ) :
    HasDerivAt (chiCore d k) (chiCoreD d k s) s := by
  have h1 : HasDerivAt (fun y => 1 - Gsm d k y) (-GsmD d k s) s :=
    (Gsm_hasDerivAt hk d s).const_sub 1
  have h2 : HasDerivAt (fun y => Gsm d k (-y)) (-GsmD d k (-s)) s := by
    have h := (Gsm_hasDerivAt hk d (-s)).comp s (hasDerivAt_neg s)
    have hval : GsmD d k (-s) * (-1) = -GsmD d k (-s) := by ring
    rw [hval] at h
    simpa only [Function.comp_def] using h
  have h := h1.sub h2
  have hval : -GsmD d k s - -GsmD d k (-s) = chiCoreD d k s := by
    simp only [chiCoreD]
    ring
  rw [hval] at h
  exact h
theorem chiCoreD_hasDerivAt {k : ℝ} (hk : 0 < k) (d s : ℝ) :
    HasDerivAt (chiCoreD d k) (chiCoreDD d k s) s := by
  have h1 : HasDerivAt (fun y => -GsmD d k y) (-GsmDD d k s) s :=
    (GsmD_hasDerivAt hk d s).neg
  have h2 : HasDerivAt (fun y => GsmD d k (-y)) (-GsmDD d k (-s)) s := by
    have h := (GsmD_hasDerivAt hk d (-s)).comp s (hasDerivAt_neg s)
    have hval : GsmDD d k (-s) * (-1) = -GsmDD d k (-s) := by ring
    rw [hval] at h
    simpa only [Function.comp_def] using h
  have h := h1.add h2
  have hval : -GsmDD d k s + -GsmDD d k (-s) = chiCoreDD d k s := by
    simp only [chiCoreDD]
    ring
  rw [hval] at h
  exact h
theorem chiCore_mem {k : ℝ} (hk : 0 < k) {d : ℝ} (hd : 0 < d) (s : ℝ) :
    chiCore d k s ∈ Icc (0 : ℝ) 1 := by
  have hs := Gsm_mem hk d s
  have hns := Gsm_mem hk d (-s)
  have hzero : Gsm d k s = 0 ∨ Gsm d k (-s) = 0 := by
    by_cases h : s ≤ d
    · exact Or.inl (Gsm_eq_zero_of_le hk h)
    · refine Or.inr (Gsm_eq_zero_of_le hk ?_)
      linarith
  constructor
  · rcases hzero with h | h <;>
      simp only [chiCore, h] <;> linarith [hs.2, hns.2, hs.1, hns.1]
  · have h1 : 0 ≤ Gsm d k s := hs.1
    have h2 : 0 ≤ Gsm d k (-s) := hns.1
    simp only [chiCore]
    linarith
theorem chiCore_eq_one {k : ℝ} (hk : 0 < k) (d : ℝ) {s : ℝ} (hs : |s| ≤ d) :
    chiCore d k s = 1 := by
  have h1 : Gsm d k s = 0 := Gsm_eq_zero_of_le hk (le_of_le_of_eq (abs_le.mp hs).2 rfl)
  have h2 : Gsm d k (-s) = 0 := Gsm_eq_zero_of_le hk (by linarith [(abs_le.mp hs).1])
  simp only [chiCore, h1, h2]
  ring
theorem chiCore_eq_zero {k : ℝ} (hk : 0 < k) {d : ℝ} (hd : 0 < d) {s : ℝ}
    (hs : d + k ≤ |s|) :
    chiCore d k s = 0 := by
  rcases lt_or_ge s 0 with h | h
  · have h1 : Gsm d k s = 0 := Gsm_eq_zero_of_le hk (by linarith)
    have h2 : Gsm d k (-s) = 1 := by
      refine Gsm_eq_one_of_le hk ?_
      rw [abs_of_neg h] at hs
      linarith
    simp only [chiCore, h1, h2]
    ring
  · have h1 : Gsm d k s = 1 := by
      refine Gsm_eq_one_of_le hk ?_
      rwa [abs_of_nonneg h] at hs
    have h2 : Gsm d k (-s) = 0 := by
      refine Gsm_eq_zero_of_le hk ?_
      linarith
    simp only [chiCore, h1, h2]
    ring
theorem chiCore_continuous {k : ℝ} (d : ℝ) : Continuous (chiCore d k) := by
  have h : chiCore d k = fun s => 1 - Gsm d k s - Gsm d k (-s) := rfl
  rw [h]
  exact (continuous_const.sub (Gsm_continuous d)).sub ((Gsm_continuous d).comp continuous_neg)
theorem chiCoreD_continuous {k : ℝ} (d : ℝ) : Continuous (chiCoreD d k) := by
  have h : chiCoreD d k = fun s => -GsmD d k s + GsmD d k (-s) := rfl
  rw [h]
  exact ((GsmD_continuous d).neg).add ((GsmD_continuous d).comp continuous_neg)
theorem chiCoreDD_continuous {k : ℝ} (d : ℝ) : Continuous (chiCoreDD d k) := by
  have h : chiCoreDD d k = fun s => -GsmDD d k s - GsmDD d k (-s) := rfl
  rw [h]
  exact ((GsmDD_continuous d).neg).sub ((GsmDD_continuous d).comp continuous_neg)
theorem abs_chiCoreD_le {k : ℝ} (hk : 0 < k) (d s : ℝ) : |chiCoreD d k s| ≤ 60 / k := by
  have h1 := abs_GsmD_le hk d s
  have h2 := abs_GsmD_le hk d (-s)
  have h : |chiCoreD d k s| ≤ |GsmD d k s| + |GsmD d k (-s)| := by
    simp only [chiCoreD]
    calc |-GsmD d k s + GsmD d k (-s)| ≤ |-GsmD d k s| + |GsmD d k (-s)| := abs_add_le _ _
      _ = |GsmD d k s| + |GsmD d k (-s)| := by rw [abs_neg]
  calc |chiCoreD d k s| ≤ |GsmD d k s| + |GsmD d k (-s)| := h
    _ ≤ 30 / k + 30 / k := add_le_add h1 h2
    _ = 60 / k := by ring
theorem abs_chiCoreDD_le {k : ℝ} (hk : 0 < k) (d s : ℝ) :
    |chiCoreDD d k s| ≤ 720 / k ^ 2 := by
  have h1 := abs_GsmDD_le hk d s
  have h2 := abs_GsmDD_le hk d (-s)
  have hfun : chiCoreDD d k s = -GsmDD d k s + -GsmDD d k (-s) := by
    simp only [chiCoreDD]
    ring
  have h : |chiCoreDD d k s| ≤ |GsmDD d k s| + |GsmDD d k (-s)| := by
    rw [hfun]
    calc |(-GsmDD d k s) + (-GsmDD d k (-s))|
        ≤ |-GsmDD d k s| + |-GsmDD d k (-s)| := abs_add_le _ _
      _ = |GsmDD d k s| + |GsmDD d k (-s)| := by rw [abs_neg, abs_neg]
  have hsum : 360 / k ^ 2 + 360 / k ^ 2 = 720 / k ^ 2 := by ring
  linarith
noncomputable def chiCand (P : EquationData) (d k : ℝ) : Side → Field :=
  fun _ x t => chiCore d k (x - P.x0 t)
theorem dx_chiCand {P : EquationData} {d k : ℝ} (hk : 0 < k) (side : Side) (x t : ℝ) :
    dx (chiCand P d k side) x t = chiCoreD d k (x - P.x0 t) := by
  have hinner : HasDerivAt (fun y : ℝ => y - P.x0 t) 1 x :=
    (hasDerivAt_id x).sub_const (P.x0 t)
  have h := (chiCore_hasDerivAt hk d (x - P.x0 t)).comp x hinner
  have hval : chiCoreD d k (x - P.x0 t) * 1 = chiCoreD d k (x - P.x0 t) := by ring
  rw [hval] at h
  exact h.deriv
theorem dxx_chiCand {P : EquationData} {d k : ℝ} (hk : 0 < k) (side : Side) (x t : ℝ) :
    dxx (chiCand P d k side) x t = chiCoreDD d k (x - P.x0 t) := by
  have hfun : (fun y => dx (chiCand P d k side) y t) = fun y => chiCoreD d k (y - P.x0 t) := by
    funext y
    exact dx_chiCand hk side y t
  simp only [dxx, hfun]
  have hinner : HasDerivAt (fun y : ℝ => y - P.x0 t) 1 x :=
    (hasDerivAt_id x).sub_const (P.x0 t)
  have h := (chiCoreD_hasDerivAt hk d (x - P.x0 t)).comp x hinner
  have hval : chiCoreDD d k (x - P.x0 t) * 1 = chiCoreDD d k (x - P.x0 t) := by ring
  rw [hval] at h
  have hfun : (chiCoreD d k ∘ fun y : ℝ => y - P.x0 t)
      = fun y => chiCoreD d k (y - P.x0 t) := rfl
  rw [hfun] at h
  exact h.deriv
theorem dt_chiCand {P : EquationData} {d k : ℝ} (hk : 0 < k) (side : Side) (x t : ℝ)
    (hx0 : DifferentiableAt ℝ P.x0 t) :
    dt (chiCand P d k side) x t = chiCoreD d k (x - P.x0 t) * -(deriv P.x0 t) := by
  have hinner : HasDerivAt (fun s : ℝ => x - P.x0 s) (-(deriv P.x0 t)) t := by
    have h := (hasDerivAt_const (x := t) (c := x)).sub hx0.hasDerivAt
    have hfun : ((fun _ => x) - P.x0 : ℝ → ℝ) = fun s => x - P.x0 s := rfl
    rw [hfun, zero_sub] at h
    exact h
  have h := (chiCore_hasDerivAt hk d (x - P.x0 t)).comp t hinner
  have hfun : (chiCore d k ∘ fun s : ℝ => x - P.x0 s)
      = fun s => chiCore d k (x - P.x0 s) := rfl
  rw [hfun] at h
  exact h.deriv
theorem chi_regular {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) {d k : ℝ} (hk : 0 < k) (side : Side) :
    ParabolicC21On (chiCand P d k side) (sideOpen P side) := by
  have hx0 : ContDiff ℝ 1 P.x0 := i.toInputs.hx.of_le (by norm_num)
  have hxc : Continuous (fun p : ℝ × ℝ => p.1 - P.x0 p.2) :=
    continuous_fst.sub (hx0.continuous.comp continuous_snd)
  have hcd : Continuous (fun p : ℝ × ℝ => chiCoreD d k (p.1 - P.x0 p.2)) :=
    (chiCoreD_continuous d).comp hxc
  have hcdd : Continuous (fun p : ℝ × ℝ => chiCoreDD d k (p.1 - P.x0 p.2)) :=
    (chiCoreDD_continuous d).comp hxc
  have hx0d : Continuous (fun t => deriv P.x0 t) := hx0.continuous_deriv (by norm_num)
  have hcdt : Continuous (fun p : ℝ × ℝ =>
      chiCoreD d k (p.1 - P.x0 p.2) * -(deriv P.x0 p.2)) :=
    hcd.mul (hx0d.comp continuous_snd |>.neg)
  refine
  { continuous := by
      show ContinuousOn (fun p : ℝ × ℝ => chiCore d k (p.1 - P.x0 p.2)) (sideOpen P side)
      exact ((chiCore_continuous d).comp hxc).continuousOn
    has_dx := ?_
    continuous_dx := by
      refine hcd.continuousOn.congr ?_
      intro p hp
      exact dx_chiCand hk side p.1 p.2
    has_dxx := ?_
    has_dt := ?_
    continuous_dxx := by
      refine hcdd.continuousOn.congr ?_
      intro p hp
      exact dxx_chiCand hk side p.1 p.2
    continuous_dt := by
      refine hcdt.continuousOn.congr ?_
      intro p hp
      exact dt_chiCand hk side p.1 p.2 (hx0.differentiable (by norm_num) p.2) }
  · intro p hp
    rw [dx_chiCand hk side p.1 p.2]
    have hinner : HasDerivAt (fun y : ℝ => y - P.x0 p.2) 1 p.1 :=
      (hasDerivAt_id p.1).sub_const (P.x0 p.2)
    have h := (chiCore_hasDerivAt hk d (p.1 - P.x0 p.2)).comp p.1 hinner
    have hval : chiCoreD d k (p.1 - P.x0 p.2) * 1 = chiCoreD d k (p.1 - P.x0 p.2) := by ring
    rw [hval] at h
    exact h
  · intro p hp
    have hfun : (fun y => dx (chiCand P d k side) y p.2)
        = fun y => chiCoreD d k (y - P.x0 p.2) := by
      funext y
      exact dx_chiCand hk side y p.2
    have hdxx : dxx (chiCand P d k side) p.1 p.2 = chiCoreDD d k (p.1 - P.x0 p.2) := by
      simp only [dxx, hfun]
      have hinner : HasDerivAt (fun y : ℝ => y - P.x0 p.2) 1 p.1 :=
        (hasDerivAt_id p.1).sub_const (P.x0 p.2)
      have h := (chiCoreD_hasDerivAt hk d (p.1 - P.x0 p.2)).comp p.1 hinner
      have hval : chiCoreDD d k (p.1 - P.x0 p.2) * 1 = chiCoreDD d k (p.1 - P.x0 p.2) := by ring
      rw [hval] at h
      have hcomp : (chiCoreD d k ∘ fun y : ℝ => y - P.x0 p.2)
          = fun y => chiCoreD d k (y - P.x0 p.2) := rfl
      rw [hcomp] at h
      exact h.deriv
    rw [hdxx]
    have hinner : HasDerivAt (fun y : ℝ => y - P.x0 p.2) 1 p.1 :=
      (hasDerivAt_id p.1).sub_const (P.x0 p.2)
    have h := (chiCoreD_hasDerivAt hk d (p.1 - P.x0 p.2)).comp p.1 hinner
    have hval : chiCoreDD d k (p.1 - P.x0 p.2) * 1 = chiCoreDD d k (p.1 - P.x0 p.2) := by ring
    rw [hval] at h
    have hcomp : (chiCoreD d k ∘ fun y : ℝ => y - P.x0 p.2)
        = fun y => chiCoreD d k (y - P.x0 p.2) := rfl
    rw [hcomp] at h
    rw [← hfun] at h
    exact h
  · intro p hp
    rw [dt_chiCand hk side p.1 p.2 (hx0.differentiable (by norm_num) p.2)]
    have hinner : HasDerivAt (fun s : ℝ => p.1 - P.x0 s) (-(deriv P.x0 p.2)) p.2 := by
      have h := (hasDerivAt_const (x := p.2) (c := p.1)).sub
        (hx0.differentiable (by norm_num) p.2).hasDerivAt
      have hfun : ((fun _ => p.1) - P.x0 : ℝ → ℝ) = fun s => p.1 - P.x0 s := rfl
      rw [hfun, zero_sub] at h
      exact h
    have h := (chiCore_hasDerivAt hk d (p.1 - P.x0 p.2)).comp p.2 hinner
    have hfun : (chiCore d k ∘ fun s : ℝ => p.1 - P.x0 s)
        = fun s => chiCore d k (p.1 - P.x0 s) := rfl
    rw [hfun] at h
    exact h
theorem chi_range {P : EquationData} {d k : ℝ} (hk : 0 < k) (hd : 0 < d) (side : Side)
    (x t : ℝ) : chiCand P d k side x t ∈ Icc (0 : ℝ) 1 :=
  chiCore_mem hk hd (x - P.x0 t)
theorem chi_near {P : EquationData} {d k : ℝ} (hk : 0 < k) (side : Side) {x t : ℝ}
    (h : |x - P.x0 t| ≤ d) : chiCand P d k side x t = 1 :=
  chiCore_eq_one hk d h
theorem chi_outer_near {P : EquationData} {d k : ℝ} (hk : 0 < k) (hd : 0 < d)
    (side : Side) {x t : ℝ} (h : d + k ≤ |x - P.x0 t|) : chiCand P d k side x t = 0 :=
  chiCore_eq_zero hk hd h
theorem chi_periodic {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) {d k : ℝ} (side : Side) (x t : ℝ) :
    chiCand P d k side x (t + P.T) = chiCand P d k side x t := by
  show chiCore d k (x - P.x0 (t + P.T)) = chiCore d k (x - P.x0 t)
  rw [i.toInputs.h.geometry.interface_periodic t]
theorem exists_abs_bound {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hf : Continuous f)
    (hp : Function.Periodic f T) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |f t| ≤ M := by
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, le_rfl, hT.le⟩ (hf.abs.continuousOn : ContinuousOn (fun t => |f t|) (Icc 0 T))
  refine ⟨|f z|, abs_nonneg _, fun t => ?_⟩
  have hred : f t = f (t - ⌊t / T⌋ * T) := by
    have key := hp.int_mul ⌊t / T⌋ (t - ⌊t / T⌋ * T)
    rw [show t - ⌊t / T⌋ * T + ⌊t / T⌋ * T = t from by ring] at key
    exact key
  have hmem : t - ⌊t / T⌋ * T ∈ Icc (0 : ℝ) T := by
    have h1 : (⌊t / T⌋ : ℝ) ≤ t / T := Int.floor_le _
    have h2 : t / T < ⌊t / T⌋ + 1 := Int.lt_floor_add_one _
    constructor
    · have h1' : (⌊t / T⌋ : ℝ) * T ≤ t := by
        rw [le_div_iff₀ hT] at h1
        linarith
      linarith
    · have h2' : t < ((⌊t / T⌋ : ℝ) + 1) * T := by
        rw [div_lt_iff₀ hT] at h2
        linarith
      nlinarith
  rw [hred]
  exact hmax hmem
theorem exists_rho {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ t, |P.x0 t| ≤ ρ := by
  have hT : 0 < P.T := i.toInputs.h.geometry.period_pos
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, le_rfl, hT.le⟩ (i.toInputs.hx.continuous.abs.continuousOn :
      ContinuousOn (fun t => |P.x0 t|) (Icc 0 P.T))
  have hz1 : |P.x0 z| < 1 := by
    have h := i.toInputs.h.geometry.interface_inside z
    rw [abs_lt]
    exact h
  refine ⟨max |P.x0 z| (1 / 2), lt_max_of_lt_right (by norm_num), ?_, fun t => ?_⟩
  · rw [max_lt_iff]
    exact ⟨hz1, by norm_num⟩
  · have hred : P.x0 t = P.x0 (t - ⌊t / P.T⌋ * P.T) := by
      have hper : Function.Periodic P.x0 P.T :=
        fun s => i.toInputs.h.geometry.interface_periodic s
      have key := hper.int_mul ⌊t / P.T⌋ (t - ⌊t / P.T⌋ * P.T)
      rw [show t - ⌊t / P.T⌋ * P.T + ⌊t / P.T⌋ * P.T = t from by ring] at key
      exact key
    rw [hred]
    exact le_trans (hmax (rep_mem i t)) (le_max_left _ _)
theorem exists_deriv_bound {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∃ X : ℝ, 0 ≤ X ∧ ∀ t, |deriv P.x0 t| ≤ X := by
  have hT : 0 < P.T := i.toInputs.h.geometry.period_pos
  have hd1 : Continuous (deriv P.x0) := by
    have hx1 : ContDiff ℝ 2 P.x0 := i.toInputs.hx.of_le (by norm_num)
    exact hx1.continuous_deriv (by norm_num)
  have hper : Function.Periodic P.x0 P.T :=
    fun t => i.toInputs.h.geometry.interface_periodic t
  have hp1 : Function.Periodic (deriv P.x0) P.T :=
    DiplomPhysical.Pullback.LayerForcing.period_deriv hper
  exact exists_abs_bound hT hd1 hp1
theorem chi_separation {ρ : ℝ} (_h0 : 0 < ρ) (h1 : ρ < 1) :
    let d := (1 - ρ) / 8
    let k := (1 - ρ) / 4
    0 < d ∧ 0 < k ∧ d + k ≤ 1 - d - ρ := by
  intro d k
  refine ⟨by positivity, by positivity, ?_⟩
  show (1 - ρ) / 8 + (1 - ρ) / 4 ≤ 1 - (1 - ρ) / 8 - ρ
  nlinarith
theorem chi_derivatives {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) {d k X : ℝ} (hk : 0 < k)
    (hXb : ∀ t, |deriv P.x0 t| ≤ X) :
    ∀ side x t, (x, t) ∈ sideDomain P side →
      |dx (chiCand P d k side) x t| + |dxx (chiCand P d k side) x t|
        + |dt (chiCand P d k side) x t| ≤ 60 / k + 720 / k ^ 2 + (60 / k) * X := by
  intro side x t _
  have hx0 : ContDiff ℝ 1 P.x0 := i.toInputs.hx.of_le (by norm_num)
  have h1 : |dx (chiCand P d k side) x t| ≤ 60 / k := by
    rw [dx_chiCand hk side x t]
    exact abs_chiCoreD_le hk d (x - P.x0 t)
  have h2 : |dxx (chiCand P d k side) x t| ≤ 720 / k ^ 2 := by
    rw [dxx_chiCand hk side x t]
    exact abs_chiCoreDD_le hk d (x - P.x0 t)
  have h3 : |dt (chiCand P d k side) x t| ≤ (60 / k) * X := by
    rw [dt_chiCand hk side x t (hx0.differentiable (by norm_num) t)]
    rw [abs_mul, abs_neg]
    have hb : |chiCoreD d k (x - P.x0 t)| ≤ 60 / k := abs_chiCoreD_le hk d (x - P.x0 t)
    exact mul_le_mul hb (hXb t) (abs_nonneg _) (by positivity)
  linarith
theorem chi_cutoff_outer {P : EquationData} {ρ d k : ℝ} (hρ : ∀ t, |P.x0 t| ≤ ρ)
    (hk : 0 < k) (hd : 0 < d) (hsep : d + k ≤ 1 - d - ρ) (side : Side) {x t : ℝ}
    (hx : (x, t) ∈ sideDomain P side) (h : |x - outerEndpoint side| ≤ d) :
    chiCand P d k side x t = 0 := by
  have hρ0 : 0 ≤ ρ := le_trans (abs_nonneg (P.x0 0)) (hρ 0)
  have hd2 : 2 * d + k ≤ 1 - ρ := by linarith
  have hd1 : d < 1 / 2 := by linarith
  have hxabs : 1 - d ≤ |x| := by
    have hb := abs_le.mp h
    cases side
    ·
      simp only [outerEndpoint] at hb
      have hx1 : x ≤ -1 + d := by linarith [hb.2]
      have hneg : x ≤ 0 := by linarith
      rw [abs_of_nonpos hneg]
      linarith
    · simp only [outerEndpoint] at hb
      have hx1 : 1 - d ≤ x := by linarith [hb.1]
      rw [abs_of_nonneg (by linarith)]
      exact hx1
  refine chi_outer_near hk hd side ?_
  have htri : |x| - |P.x0 t| ≤ |x - P.x0 t| := by
    have h := abs_abs_sub_abs_le_abs_sub x (P.x0 t)
    have h2 := le_abs_self (|x| - |P.x0 t|)
    linarith
  have hbnd : d + k ≤ |x| - |P.x0 t| := by
    have := hρ t
    linarith [hxabs, this, hd2]
  linarith
end Rev128SecondOrderBarrier
