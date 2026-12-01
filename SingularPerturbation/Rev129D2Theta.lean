import SingularPerturbation.Rev129D2Gaussian

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology

namespace Rev129PeriodicTransmission

theorem summable_exp_neg_mul_sq_int {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℤ => Real.exp (-c * (k : ℝ) ^ 2)) := by
  have h := HurwitzKernelBounds.summable_f_int 0 0 (by positivity : 0 < c / Real.pi)
  refine h.congr fun k => ?_
  simp only [HurwitzKernelBounds.f_int, pow_zero, one_mul, add_zero]
  congr 1
  field_simp

theorem summable_exp_neg_mul_sq_nat {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ => Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2)) := by
  have h := (summable_exp_neg_mul_sq_int hc).comp_injective
    (fun (a b : ℕ) (h : ((a + 1 : ℕ) : ℤ) = ((b + 1 : ℕ) : ℤ)) => by omega)
  refine h.congr fun n => ?_
  simp

theorem sum_exp_neg_sq_le_sqrt {c : ℝ} (hc : 0 < c) :
    ∑' n : ℕ, Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) ≤
      Real.sqrt (Real.pi / (4 * c)) := by
  let f : ℝ → ℝ := fun x => Real.exp (-c * x ^ 2)
  have hf_cont : Continuous f :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))
  have hf_int : Integrable f := by
    simpa [f] using integrable_pow_mul_exp_neg_sq 0 hc
  have hf_dec : AntitoneOn f (Ici 0) := by
    intro x hx y _hxy hle
    simp only [f, Real.exp_le_exp]
    have hx0 : 0 ≤ x := hx
    have hsq : x ^ 2 ≤ y ^ 2 := sq_le_sq' (by linarith) hle
    nlinarith [mul_le_mul_of_nonneg_left hsq hc.le]
  have hterm : ∀ n : ℕ, f ((n + 1 : ℕ) : ℝ) ≤ ∫ x in (n : ℝ)..(n + 1 : ℝ), f x := by
    intro n
    have hle : (n : ℝ) ≤ (n + 1 : ℝ) := by linarith
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hbd : ∀ x ∈ Icc (n : ℝ) (n + 1 : ℝ), f ((n + 1 : ℕ) : ℝ) ≤ f x := by
      intro x hx
      refine hf_dec (mem_Ici.mpr (by linarith [hx.1]))
        (mem_Ici.mpr (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))) ?_
      push_cast; exact hx.2
    have hint := intervalIntegral.integral_mono_on hle (intervalIntegrable_const (μ := volume))
      (hf_cont.intervalIntegrable _ _) hbd
    simpa using hint
  have hpartial : ∀ N : ℕ, ∑ n ∈ Finset.range N, f ((n + 1 : ℕ) : ℝ) ≤
      Real.sqrt (Real.pi / (4 * c)) := by
    intro N
    have hsum_le : ∑ n ∈ Finset.range N, f ((n + 1 : ℕ) : ℝ) ≤
        ∑ n ∈ Finset.range N, ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), f x :=
      Finset.sum_le_sum fun n _ => by simpa [Nat.cast_add, Nat.cast_one] using hterm n
    have hconcat : ∑ n ∈ Finset.range N, ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), f x =
        ∫ x in (0 : ℝ)..(N : ℝ), f x := by
      simpa using intervalIntegral.sum_integral_adjacent_intervals (a := fun n : ℕ => (n : ℝ))
        (fun k _ => hf_cont.intervalIntegrable _ _)
    have heven : ∫ x in (-(N : ℝ))..(N : ℝ), f x = 2 * ∫ x in (0 : ℝ)..(N : ℝ), f x := by
      have hsplit : ∫ x in (-(N : ℝ))..(N : ℝ), f x =
          (∫ x in (-(N : ℝ))..0, f x) + (∫ x in (0 : ℝ)..(N : ℝ), f x) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
      have hleft : ∫ x in (-(N : ℝ))..0, f x = ∫ x in (0 : ℝ)..(N : ℝ), f x := by
        have hcneg := intervalIntegral.integral_comp_neg f (a := (0 : ℝ)) (b := (N : ℝ))
        simp only [neg_zero] at hcneg
        calc ∫ x in (-(N : ℝ))..0, f x = ∫ x in (0 : ℝ)..(N : ℝ), f (-x) := hcneg.symm
          _ = ∫ x in (0 : ℝ)..(N : ℝ), f x := by congr 1; funext x; simp [f]
      rw [hsplit, hleft]; ring
    have hle_all : ∫ x in (-(N : ℝ))..(N : ℝ), f x ≤ ∫ x : ℝ, f x := by
      have h0N : -(N : ℝ) ≤ (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
      rw [intervalIntegral.integral_of_le h0N]
      exact setIntegral_le_integral hf_int (Eventually.of_forall fun x => (Real.exp_pos _).le)
    have hint_f : ∫ x : ℝ, f x = Real.sqrt (Real.pi / c) := by
      have h1 := H_integral_eq_one (r := 1 / (4 * c)) (by positivity)
      have heq : (fun x => H (1 / (4 * c)) x) =
          fun x => f x / Real.sqrt (Real.pi / c) := by
        funext x; simp only [H_def, f]; congr 2
        · field_simp
        · field_simp
      rw [heq, integral_div, div_eq_one_iff_eq (Real.sqrt_pos.mpr (by positivity)).ne'] at h1
      exact h1
    have hsqrt_eq : (1 / 2 : ℝ) * Real.sqrt (Real.pi / c) = Real.sqrt (Real.pi / (4 * c)) := by
      rw [show Real.pi / (4 * c) = (1 / 2) ^ 2 * (Real.pi / c) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    linarith [hsum_le, hconcat, heven, hle_all, hint_f, hsqrt_eq]
  exact (summable_exp_neg_mul_sq_nat hc).tsum_le_of_sum_range_le hpartial

theorem summable_lattice_exp_neg {r : ℝ} (hr : 0 < r) (z : ℝ) :
    Summable (fun k : ℤ => Real.exp (-(z + 4 * (k : ℝ)) ^ 2 / (16 * r))) := by
  let k₀ : ℤ := -⌊z / 4 + 1 / 2⌋
  have hk₀_bd : |z + 4 * (k₀ : ℝ)| ≤ 2 := by
    have h1 : (⌊z / 4 + 1 / 2⌋ : ℝ) ≤ z / 4 + 1 / 2 := Int.floor_le _
    have h2 : z / 4 + 1 / 2 < (⌊z / 4 + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    rw [abs_le]
    have hcast : (k₀ : ℝ) = -(⌊z / 4 + 1 / 2⌋ : ℝ) := by simp [k₀]
    constructor <;> linarith
  have hshift_bd : ∀ n : ℤ, n ≠ 0 →
      Real.exp (-(z + 4 * ((k₀ + n : ℤ) : ℝ)) ^ 2 / (16 * r)) ≤
        Real.exp (-(1 / (4 * r)) * (n : ℝ) ^ 2) := by
    intro n hn
    rw [Real.exp_le_exp]
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have htri : 2 * |(n : ℝ)| ≤ |z + 4 * ((k₀ + n : ℤ) : ℝ)| := by
      have hsplit : z + 4 * ((k₀ + n : ℤ) : ℝ) = 4 * (n : ℝ) + (z + 4 * (k₀ : ℝ)) := by
        push_cast; ring
      have h4 : |4 * (n : ℝ)| = 4 * |(n : ℝ)| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hab : |4 * (n : ℝ)| - |z + 4 * (k₀ : ℝ)| ≤ |4 * (n : ℝ) + (z + 4 * (k₀ : ℝ))| := by
        have := abs_add_le (4 * (n : ℝ) + (z + 4 * (k₀ : ℝ))) (-(z + 4 * (k₀ : ℝ)))
        simp only [add_neg_cancel_right, abs_neg] at this
        linarith
      rw [hsplit]
      linarith
    have hsq : 4 * (n : ℝ) ^ 2 ≤ (z + 4 * ((k₀ + n : ℤ) : ℝ)) ^ 2 := by
      have h := sq_le_sq' (by linarith [abs_nonneg (n : ℝ)]) htri
      rw [mul_pow, sq_abs, sq_abs] at h
      linarith
    have hdiv : (n : ℝ) ^ 2 / (4 * r) ≤ (z + 4 * ((k₀ + n : ℤ) : ℝ)) ^ 2 / (16 * r) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith [show -(1 / (4 * r)) * (n : ℝ) ^ 2 = -((n : ℝ) ^ 2 / (4 * r)) by ring,
      show -(z + 4 * ((k₀ + n : ℤ) : ℝ)) ^ 2 / (16 * r) =
        -((z + 4 * ((k₀ + n : ℤ) : ℝ)) ^ 2 / (16 * r)) by ring]
  have hsingle : Summable (fun n : ℤ => if n = (0 : ℤ) then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {(0 : ℤ)}) fun n hn => by
      simp only [Finset.mem_singleton] at hn; simp [hn]
  have hre : Summable (fun n : ℤ => Real.exp (-(z + 4 * ((k₀ + n : ℤ) : ℝ)) ^ 2 / (16 * r))) := by
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) ?_
      ((summable_exp_neg_mul_sq_int (by positivity : 0 < 1 / (4 * r))).add hsingle)
    intro n
    by_cases hn : n = 0
    · subst hn
      simp only [↓reduceIte]
      have hexp1 : Real.exp (-(z + 4 * ((k₀ + 0 : ℤ) : ℝ)) ^ 2 / (16 * r)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
      linarith [Real.exp_pos (-(1 / (4 * r)) * ((0 : ℤ) : ℝ) ^ 2)]
    · simp only [hn, ↓reduceIte, add_zero]
      exact hshift_bd n hn
  exact (Equiv.addLeft k₀).summable_iff.mp hre

theorem lattice_exp_sum_le {r r₀ : ℝ} (hr : 0 < r) (hrr₀ : r ≤ r₀) (z : ℝ) :
    ∑' k : ℤ, Real.exp (-(z + 4 * (k : ℝ)) ^ 2 / (16 * r)) ≤
      1 + 2 * Real.sqrt (Real.pi * r₀) := by
  have hr₀ : 0 < r₀ := lt_of_lt_of_le hr hrr₀
  let k₀ : ℤ := -⌊z / 4 + 1 / 2⌋
  have hk₀_bd : |z + 4 * (k₀ : ℝ)| ≤ 2 := by
    have h1 : (⌊z / 4 + 1 / 2⌋ : ℝ) ≤ z / 4 + 1 / 2 := Int.floor_le _
    have h2 : z / 4 + 1 / 2 < (⌊z / 4 + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    rw [abs_le]
    have hcast : (k₀ : ℝ) = -(⌊z / 4 + 1 / 2⌋ : ℝ) := by simp [k₀]
    constructor <;> linarith
  have hshift_bd : ∀ n : ℤ, n ≠ 0 →
      Real.exp (-(z + 4 * ((k₀ + n : ℤ) : ℝ)) ^ 2 / (16 * r)) ≤
        Real.exp (-(1 / (4 * r₀)) * (n : ℝ) ^ 2) := by
    intro n hn
    rw [Real.exp_le_exp]
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have htri : 2 * |(n : ℝ)| ≤ |z + 4 * ((k₀ + n : ℤ) : ℝ)| := by
      have hsplit : z + 4 * ((k₀ + n : ℤ) : ℝ) = 4 * (n : ℝ) + (z + 4 * (k₀ : ℝ)) := by
        push_cast; ring
      have h4 : |4 * (n : ℝ)| = 4 * |(n : ℝ)| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hab : |4 * (n : ℝ)| - |z + 4 * (k₀ : ℝ)| ≤ |4 * (n : ℝ) + (z + 4 * (k₀ : ℝ))| := by
        have := abs_add_le (4 * (n : ℝ) + (z + 4 * (k₀ : ℝ))) (-(z + 4 * (k₀ : ℝ)))
        simp only [add_neg_cancel_right, abs_neg] at this
        linarith
      rw [hsplit]
      linarith
    have hsq : 4 * (n : ℝ) ^ 2 ≤ (z + 4 * ((k₀ + n : ℤ) : ℝ)) ^ 2 := by
      have h := sq_le_sq' (by linarith [abs_nonneg (n : ℝ)]) htri
      rw [mul_pow, sq_abs, sq_abs] at h
      linarith
    have hdiv1 : (n : ℝ) ^ 2 / (4 * r₀) ≤ (n : ℝ) ^ 2 / (4 * r) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    have hdiv2 : (n : ℝ) ^ 2 / (4 * r) ≤ (z + 4 * ((k₀ + n : ℤ) : ℝ)) ^ 2 / (16 * r) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith [show -(1 / (4 * r₀)) * (n : ℝ) ^ 2 = -((n : ℝ) ^ 2 / (4 * r₀)) by ring,
      show -(z + 4 * ((k₀ + n : ℤ) : ℝ)) ^ 2 / (16 * r) =
        -((z + 4 * ((k₀ + n : ℤ) : ℝ)) ^ 2 / (16 * r)) by ring]
  have hsum := summable_lattice_exp_neg hr z
  have hre_eq : ∑' k : ℤ, Real.exp (-(z + 4 * (k : ℝ)) ^ 2 / (16 * r)) =
      ∑' n : ℤ, Real.exp (-(z + 4 * ((k₀ + n : ℤ) : ℝ)) ^ 2 / (16 * r)) :=
    ((Equiv.addLeft k₀).tsum_eq (fun k : ℤ => Real.exp (-(z + 4 * (k : ℝ)) ^ 2 / (16 * r)))).symm
  rw [hre_eq]
  have hfin : ∀ F : Finset ℤ,
      ∑ n ∈ F, Real.exp (-(z + 4 * ((k₀ + n : ℤ) : ℝ)) ^ 2 / (16 * r)) ≤
        1 + 2 * Real.sqrt (Real.pi * r₀) := by
    intro F
    let N : ℕ := F.sup (fun n => n.natAbs)
    have hF_sub : F ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      intro n hn
      rw [Finset.mem_Icc]
      have hle : n.natAbs ≤ N := Finset.le_sup hn
      omega
    let g : ℤ → ℝ := fun n => Real.exp (-(z + 4 * ((k₀ + n : ℤ) : ℝ)) ^ 2 / (16 * r))
    have hIcc : Finset.Icc (-(N : ℤ)) (N : ℤ) =
        insert (0 : ℤ) ((Finset.range N).image (fun n : ℕ => ((n + 1 : ℕ) : ℤ)) ∪
          (Finset.range N).image (fun n : ℕ => -((n + 1 : ℕ) : ℤ))) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_range]
      constructor
      · intro ⟨hlo, hhi⟩
        rcases lt_trichotomy n 0 with hn | rfl | hn
        · right; right; refine ⟨(-n - 1).toNat, by omega, by omega⟩
        · left; rfl
        · right; left; refine ⟨(n - 1).toNat, by omega, by omega⟩
      · rintro (rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) <;> omega
    have hdisj1 : (0 : ℤ) ∉ (Finset.range N).image (fun n : ℕ => ((n + 1 : ℕ) : ℤ)) ∪
        (Finset.range N).image (fun n : ℕ => -((n + 1 : ℕ) : ℤ)) := by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, not_or, not_exists]
      exact ⟨fun a _ => by omega, fun a _ => by omega⟩
    have hdisj2 : Disjoint ((Finset.range N).image (fun n : ℕ => ((n + 1 : ℕ) : ℤ)))
        ((Finset.range N).image (fun n : ℕ => -((n + 1 : ℕ) : ℤ))) := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_image, Finset.mem_range]
      rintro x ⟨a, _, rfl⟩ ⟨b, _, hb⟩; omega
    have hg0 : g 0 ≤ 1 := by
      simp only [g, Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    have hg_pos : ∑ n ∈ (Finset.range N).image (fun n : ℕ => ((n + 1 : ℕ) : ℤ)), g n ≤
        ∑ n ∈ Finset.range N, Real.exp (-(1 / (4 * r₀)) * ((n + 1 : ℕ) : ℝ) ^ 2) := by
      rw [Finset.sum_image (fun a _ b _ h => by omega)]
      exact Finset.sum_le_sum fun n _ => hshift_bd ((n + 1 : ℕ) : ℤ) (by omega)
    have hg_neg : ∑ n ∈ (Finset.range N).image (fun n : ℕ => -((n + 1 : ℕ) : ℤ)), g n ≤
        ∑ n ∈ Finset.range N, Real.exp (-(1 / (4 * r₀)) * ((n + 1 : ℕ) : ℝ) ^ 2) := by
      rw [Finset.sum_image (fun a _ b _ h => by omega)]
      refine Finset.sum_le_sum fun n _ => ?_
      have h := hshift_bd (-((n + 1 : ℕ) : ℤ)) (by omega)
      refine h.trans_eq ?_
      congr 2; push_cast; ring
    have hsplit_fin : ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g n ≤
        1 + (∑ n ∈ Finset.range N, Real.exp (-(1 / (4 * r₀)) * ((n + 1 : ℕ) : ℝ) ^ 2) +
          ∑ n ∈ Finset.range N, Real.exp (-(1 / (4 * r₀)) * ((n + 1 : ℕ) : ℝ) ^ 2)) := by
      rw [hIcc, Finset.sum_insert hdisj1, Finset.sum_union hdisj2]
      exact add_le_add hg0 (add_le_add hg_pos hg_neg)
    have hsum_nat := sum_exp_neg_sq_le_sqrt (c := 1 / (4 * r₀)) (by positivity)
    have hpart_nat : ∑ n ∈ Finset.range N, Real.exp (-(1 / (4 * r₀)) * ((n + 1 : ℕ) : ℝ) ^ 2) ≤
        Real.sqrt (Real.pi * r₀) := by
      have h1 := (summable_exp_neg_mul_sq_nat (c := 1 / (4 * r₀)) (by positivity)).sum_le_tsum
        (Finset.range N) (fun n _ => (Real.exp_pos _).le)
      have h2 : Real.sqrt (Real.pi / (4 * (1 / (4 * r₀)))) = Real.sqrt (Real.pi * r₀) := by
        congr 1; field_simp
      exact h1.trans (hsum_nat.trans_eq h2)
    have hsub_le := Finset.sum_le_sum_of_subset_of_nonneg (f := g) hF_sub
      (fun n _ _ => (Real.exp_pos _).le)
    have h2part :
        1 + (∑ n ∈ Finset.range N, Real.exp (-(1 / (4 * r₀)) * ((n + 1 : ℕ) : ℝ) ^ 2) +
          ∑ n ∈ Finset.range N, Real.exp (-(1 / (4 * r₀)) * ((n + 1 : ℕ) : ℝ) ^ 2)) ≤
          1 + 2 * Real.sqrt (Real.pi * r₀) :=
      (add_le_add (le_refl 1) (add_le_add hpart_nat hpart_nat)).trans_eq (by ring)
    exact hsub_le.trans (hsplit_fin.trans h2part)
  have hsum_shift : Summable (fun n : ℤ =>
      Real.exp (-(z + 4 * ((k₀ + n : ℤ) : ℝ)) ^ 2 / (16 * r))) :=
    ((Equiv.addLeft k₀).summable_iff (f := fun k : ℤ =>
      Real.exp (-(z + 4 * (k : ℝ)) ^ 2 / (16 * r)))).mpr hsum
  exact hsum_shift.tsum_le_of_sum_le hfin

theorem lattice_Hderiv_tail_le (m : ℕ) {r r₀ d : ℝ} (hr : 0 < r) (hrr₀ : r ≤ r₀) (hd : 0 < d)
    (z : ℝ) (S : Set ℤ) (hS : ∀ k ∈ S, d ≤ |z + 4 * (k : ℝ)|) :
    ∑' k : S, |Hderiv m r (z + 4 * (k : ℤ) : ℝ)| ≤
      Dconst m * r ^ (-(m + 1 : ℝ) / 2) * (1 + 2 * Real.sqrt (Real.pi * r₀)) *
        Real.exp (-(d ^ 2) / (16 * r)) := by
  have hD := Dconst_nonneg m
  let c : ℝ := Dconst m * r ^ (-(m + 1 : ℝ) / 2) * Real.exp (-(d ^ 2) / (16 * r))
  have hc : 0 ≤ c := by positivity
  have hpt : ∀ k : S, |Hderiv m r (z + 4 * ((k : ℤ) : ℝ))| ≤
      c * Real.exp (-(z + 4 * ((k : ℤ) : ℝ)) ^ 2 / (16 * r)) := by
    intro ⟨k, hk⟩
    have h1 := Hderiv_pointwise_bound m hr (z + 4 * (k : ℝ))
    have hdk : d ≤ |z + 4 * (k : ℝ)| := hS k hk
    have hsq : d ^ 2 ≤ (z + 4 * (k : ℝ)) ^ 2 := by
      have := sq_le_sq' (by linarith) hdk
      simpa [sq_abs] using this
    have hexp : Real.exp (-(z + 4 * (k : ℝ)) ^ 2 / (16 * r)) ≤ Real.exp (-(d ^ 2) / (16 * r)) := by
      rw [Real.exp_le_exp]
      exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
    have hsplit : Real.exp (-(z + 4 * (k : ℝ)) ^ 2 / (8 * r)) =
        Real.exp (-(z + 4 * (k : ℝ)) ^ 2 / (16 * r)) *
          Real.exp (-(z + 4 * (k : ℝ)) ^ 2 / (16 * r)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit] at h1
    refine h1.trans ?_
    have hmul := mul_le_mul_of_nonneg_right hexp
      (Real.exp_pos (-(z + 4 * (k : ℝ)) ^ 2 / (16 * r))).le
    calc Dconst m * r ^ (-(m + 1 : ℝ) / 2) *
            (Real.exp (-(z + 4 * (k : ℝ)) ^ 2 / (16 * r)) *
              Real.exp (-(z + 4 * (k : ℝ)) ^ 2 / (16 * r)))
        ≤ Dconst m * r ^ (-(m + 1 : ℝ) / 2) *
            (Real.exp (-(d ^ 2) / (16 * r)) *
              Real.exp (-(z + 4 * (k : ℝ)) ^ 2 / (16 * r))) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = c * Real.exp (-(z + 4 * (k : ℝ)) ^ 2 / (16 * r)) := by ring
  have hsum_all : Summable (fun k : S => Real.exp (-(z + 4 * ((k : ℤ) : ℝ)) ^ 2 / (16 * r))) :=
    (summable_lattice_exp_neg hr z).subtype S
  have hsum_c : Summable (fun k : S => c * Real.exp (-(z + 4 * ((k : ℤ) : ℝ)) ^ 2 / (16 * r))) :=
    hsum_all.mul_left c
  have hsum_lhs : Summable (fun k : S => |Hderiv m r (z + 4 * ((k : ℤ) : ℝ))|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hpt hsum_c
  have hle1 : ∑' k : S, |Hderiv m r (z + 4 * ((k : ℤ) : ℝ))| ≤
      ∑' k : S, c * Real.exp (-(z + 4 * ((k : ℤ) : ℝ)) ^ 2 / (16 * r)) :=
    hsum_lhs.tsum_le_tsum hpt hsum_c
  have hle2 : ∑' k : S, Real.exp (-(z + 4 * ((k : ℤ) : ℝ)) ^ 2 / (16 * r)) ≤
      ∑' k : ℤ, Real.exp (-(z + 4 * (k : ℝ)) ^ 2 / (16 * r)) := by
    rw [tsum_subtype S (fun k : ℤ => Real.exp (-(z + 4 * (k : ℝ)) ^ 2 / (16 * r)))]
    exact ((summable_lattice_exp_neg hr z).indicator S).tsum_le_tsum
      (fun k => by by_cases hk : k ∈ S <;> simp [Set.indicator, hk, (Real.exp_pos _).le])
      (summable_lattice_exp_neg hr z)
  have hle3 := lattice_exp_sum_le hr hrr₀ z
  rw [tsum_mul_left] at hle1
  calc ∑' k : S, |Hderiv m r (z + 4 * ((k : ℤ) : ℝ))|
      ≤ c * ∑' k : S, Real.exp (-(z + 4 * ((k : ℤ) : ℝ)) ^ 2 / (16 * r)) := hle1
    _ ≤ c * ∑' k : ℤ, Real.exp (-(z + 4 * (k : ℝ)) ^ 2 / (16 * r)) :=
        mul_le_mul_of_nonneg_left hle2 hc
    _ ≤ c * (1 + 2 * Real.sqrt (Real.pi * r₀)) := mul_le_mul_of_nonneg_left hle3 hc
    _ = _ := by simp only [c]; ring

noncomputable def Theta4 (r z : ℝ) : ℝ := DiplomEngine.thetaKernel 4 r z

noncomputable def Theta4Deriv (m : ℕ) (r z : ℝ) : ℝ :=
  ∑' k : ℤ, Hderiv m r (z + 4 * (k : ℝ))

theorem Theta4_eq_Theta4Deriv_zero {r : ℝ} (hr : 0 < r) (z : ℝ) :
    Theta4 r z = Theta4Deriv 0 r z := by
  unfold Theta4 DiplomEngine.thetaKernel Theta4Deriv
  refine tsum_congr fun k => ?_
  exact (Hderiv_zero hr _).symm

theorem Theta4Deriv_compact_bound (m : ℕ) {a b R : ℝ} (ha : 0 < a) (hab : a ≤ b) (hR : 0 ≤ R) :
    ∃ M : ℤ → ℝ, Summable M ∧
      ∀ k : ℤ, ∀ p ∈ Icc a b ×ˢ Icc (-R) R,
        ‖Hderiv m p.1 (p.2 + 4 * (k : ℝ))‖ ≤ M k := by
  let N : ℕ := Nat.ceil (R / 2) + 1
  let A : ℝ := Dconst m * a ^ (-(m + 1 : ℝ) / 2)
  have hA : 0 ≤ A := mul_nonneg (Dconst_nonneg m) (Real.rpow_nonneg ha.le _)
  have hbpos : 0 < b := lt_of_lt_of_le ha hab
  let ind : ℤ → ℝ := fun k => if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then A else 0
  let M : ℤ → ℝ := fun k => ind k + A * Real.exp (-(1 / (2 * b)) * (k : ℝ) ^ 2)
  have hsum_ind : Summable ind := by
    refine summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) (N : ℤ)) fun k hk => ?_
    dsimp [ind]; split_ifs; rfl
  have hsum_exp : Summable (fun k : ℤ => A * Real.exp (-(1 / (2 * b)) * (k : ℝ) ^ 2)) :=
    (summable_exp_neg_mul_sq_int (by positivity : 0 < 1 / (2 * b))).mul_left A
  refine ⟨M, hsum_ind.add hsum_exp, fun k p hp => ?_⟩
  rcases hp with ⟨⟨hr1, hr2⟩, ⟨hz1, hz2⟩⟩
  have hrpos : 0 < p.1 := lt_of_lt_of_le ha hr1
  rw [Real.norm_eq_abs]
  have h1 := Hderiv_pointwise_bound m hrpos (p.2 + 4 * (k : ℝ))
  have hrpow_le : p.1 ^ (-(m + 1 : ℝ) / 2) ≤ a ^ (-(m + 1 : ℝ) / 2) := by
    rw [show -(m + 1 : ℝ) / 2 = -((m + 1 : ℝ) / 2) by ring,
      Real.rpow_neg hrpos.le, Real.rpow_neg ha.le, inv_eq_one_div, inv_eq_one_div]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos ha _)
      (Real.rpow_le_rpow ha.le hr1 (by positivity))
  have hbdA : |Hderiv m p.1 (p.2 + 4 * (k : ℝ))| ≤
      A * Real.exp (-(p.2 + 4 * (k : ℝ)) ^ 2 / (8 * b)) := by
    have hmul1 : Dconst m * p.1 ^ (-(m + 1 : ℝ) / 2) ≤ A :=
      mul_le_mul_of_nonneg_left hrpow_le (Dconst_nonneg m)
    have hexp_le : Real.exp (-(p.2 + 4 * (k : ℝ)) ^ 2 / (8 * p.1)) ≤
        Real.exp (-(p.2 + 4 * (k : ℝ)) ^ 2 / (8 * b)) := by
      rw [Real.exp_le_exp]
      have hdiv := div_le_div_of_nonneg_left (sq_nonneg (p.2 + 4 * (k : ℝ))) (by positivity)
        (by linarith : 8 * p.1 ≤ 8 * b)
      linarith [show -(p.2 + 4 * (k : ℝ)) ^ 2 / (8 * p.1) = -((p.2 + 4 * (k : ℝ)) ^ 2 / (8 * p.1)) by ring,
        show -(p.2 + 4 * (k : ℝ)) ^ 2 / (8 * b) = -((p.2 + 4 * (k : ℝ)) ^ 2 / (8 * b)) by ring]
    exact h1.trans (mul_le_mul hmul1 hexp_le (Real.exp_pos _).le hA)
  by_cases hk : k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)
  · have hexp1 : Real.exp (-(p.2 + 4 * (k : ℝ)) ^ 2 / (8 * b)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    have hA1 : A * Real.exp (-(p.2 + 4 * (k : ℝ)) ^ 2 / (8 * b)) ≤ A := by
      simpa using mul_le_mul_of_nonneg_left hexp1 hA
    have hind : ind k = A := by
      dsimp [ind]; split_ifs; rfl
    have h0 : 0 ≤ A * Real.exp (-(1 / (2 * b)) * (k : ℝ) ^ 2) :=
      mul_nonneg hA (Real.exp_pos _).le
    linarith [hbdA, hA1, hind, h0]
  · have hk_abs : R / 2 < |(k : ℝ)| := by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
      have hceil : R / 2 ≤ (Nat.ceil (R / 2) : ℝ) := Nat.le_ceil _
      have hN : (N : ℝ) = (Nat.ceil (R / 2) : ℝ) + 1 := by simp [N]
      rcases hk with hlt | hgt
      · have h1 : (k : ℝ) < -(N : ℝ) := by exact_mod_cast hlt
        exact lt_of_le_of_lt hceil (by linarith [le_abs_self (-(k : ℝ)), abs_neg (k : ℝ)])
      · have h1 : (N : ℝ) < (k : ℝ) := by exact_mod_cast hgt
        exact lt_of_le_of_lt hceil (by linarith [le_abs_self (k : ℝ)])
    have htri : 2 * |(k : ℝ)| ≤ |p.2 + 4 * (k : ℝ)| := by
      have hp2 : |p.2| ≤ R := abs_le.mpr ⟨hz1, hz2⟩
      have h4 : |4 * (k : ℝ)| = 4 * |(k : ℝ)| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have habs : |4 * (k : ℝ)| ≤ |p.2 + 4 * (k : ℝ)| + |p.2| := by
        calc |4 * (k : ℝ)| = |(p.2 + 4 * (k : ℝ)) + (-p.2)| := by congr 1; ring
          _ ≤ |p.2 + 4 * (k : ℝ)| + |-p.2| := abs_add_le _ _
          _ = |p.2 + 4 * (k : ℝ)| + |p.2| := by rw [abs_neg]
      linarith
    have hsq : 4 * (k : ℝ) ^ 2 ≤ (p.2 + 4 * (k : ℝ)) ^ 2 := by
      have h := sq_le_sq' (by linarith [abs_nonneg (k : ℝ)]) htri
      rw [mul_pow, sq_abs, sq_abs] at h
      linarith
    have hexp_le : Real.exp (-(p.2 + 4 * (k : ℝ)) ^ 2 / (8 * b)) ≤
        Real.exp (-(1 / (2 * b)) * (k : ℝ) ^ 2) := by
      rw [Real.exp_le_exp]
      have hdiv := div_le_div_of_nonneg_right hsq (by positivity : 0 ≤ 8 * b)
      linarith [show -(1 / (2 * b)) * (k : ℝ) ^ 2 = -(4 * (k : ℝ) ^ 2 / (8 * b)) by ring,
        show -(p.2 + 4 * (k : ℝ)) ^ 2 / (8 * b) = -((p.2 + 4 * (k : ℝ)) ^ 2 / (8 * b)) by ring]
    have hmul := mul_le_mul_of_nonneg_left hexp_le hA
    have hind : 0 ≤ ind k := by
      by_cases hk' : k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)
      · simp only [ind, hk', ↓reduceIte]; exact hA
      · simp only [ind, hk', ↓reduceIte]; exact le_rfl
    linarith [hbdA, hmul, hind]

theorem summable_Theta4Deriv (m : ℕ) {r : ℝ} (hr : 0 < r) (z : ℝ) :
    Summable (fun k : ℤ => Hderiv m r (z + 4 * (k : ℝ))) := by
  obtain ⟨M, hM, hbd⟩ := Theta4Deriv_compact_bound m (a := r) (b := r) (R := |z|) hr le_rfl (abs_nonneg z)
  refine Summable.of_norm_bounded hM fun k => ?_
  exact hbd k (r, z) ⟨⟨le_rfl, le_rfl⟩, ⟨neg_abs_le z, le_abs_self z⟩⟩

theorem Theta4Deriv_continuousOn (m : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ => Theta4Deriv m p.1 p.2) (Ioi 0 ×ˢ univ) := by
  rw [(isOpen_Ioi.prod isOpen_univ).continuousOn_iff]
  rintro ⟨r0, z0⟩ ⟨hr0, _⟩
  rw [mem_Ioi] at hr0
  have ha_pos : 0 < r0 / 2 := by linarith
  have hab : r0 / 2 ≤ 2 * r0 := by linarith
  have hR : 0 ≤ |z0| + 1 := by positivity
  obtain ⟨M, hM, hbd⟩ := Theta4Deriv_compact_bound m (a := r0 / 2) (b := 2 * r0) (R := |z0| + 1)
    ha_pos hab hR
  let U : Set (ℝ × ℝ) := Ioo (r0 / 2) (2 * r0) ×ˢ Ioo (-(|z0| + 1)) (|z0| + 1)
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hp0_mem : (r0, z0) ∈ U :=
    ⟨⟨by linarith, by linarith⟩,
     ⟨by linarith [neg_abs_le z0], by linarith [le_abs_self z0]⟩⟩
  have hcont_on_U : ContinuousOn (fun p : ℝ × ℝ => Theta4Deriv m p.1 p.2) U := by
    refine continuousOn_tsum (u := M) (fun k => ?_) hM
      (fun k p hp => hbd k p ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩)
    refine (Hderiv_continuousOn m).comp
      (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn ?_
    intro p hp
    exact ⟨lt_trans ha_pos hp.1.1, trivial⟩
  exact hcont_on_U.continuousAt (hU_open.mem_nhds hp0_mem)

theorem Theta4Deriv_hasDerivAt_z (m : ℕ) {r : ℝ} (hr : 0 < r) (z : ℝ) :
    HasDerivAt (Theta4Deriv m r) (Theta4Deriv (m + 1) r z) z := by
  obtain ⟨M, hM, hbd⟩ := Theta4Deriv_compact_bound (m + 1) (a := r) (b := r) (R := |z| + 1)
    hr le_rfl (by positivity)
  have hd : ∀ (k : ℤ) (y : ℝ), y ∈ Ioo (z - 1) (z + 1) →
      HasDerivAt (fun x => Hderiv m r (x + 4 * (k : ℝ))) (Hderiv (m + 1) r (y + 4 * (k : ℝ))) y := by
    intro k y _
    simpa [Function.comp_def] using
      (Hderiv_hasDerivAt_x m hr (y + 4 * (k : ℝ))).comp y ((hasDerivAt_id y).add_const (4 * (k : ℝ)))
  have hnorm : ∀ (k : ℤ) (y : ℝ), y ∈ Ioo (z - 1) (z + 1) →
      ‖Hderiv (m + 1) r (y + 4 * (k : ℝ))‖ ≤ M k := by
    intro k y hy
    refine hbd k (r, y) ⟨⟨le_rfl, le_rfl⟩, ?_⟩
    constructor <;> linarith [hy.1, hy.2, neg_abs_le z, le_abs_self z]
  unfold Theta4Deriv
  exact hasDerivAt_tsum_of_isPreconnected hM isOpen_Ioo isPreconnected_Ioo hd hnorm
    (by constructor <;> linarith : z ∈ Ioo (z - 1) (z + 1))
    (summable_Theta4Deriv m hr z)
    (by constructor <;> linarith : z ∈ Ioo (z - 1) (z + 1))

theorem Theta4Deriv_hasDerivAt_r (m : ℕ) {r : ℝ} (hr : 0 < r) (z : ℝ) :
    HasDerivAt (fun s => Theta4Deriv m s z) (Theta4Deriv (m + 2) r z) r := by
  obtain ⟨M, hM, hbd⟩ := Theta4Deriv_compact_bound (m + 2) (a := r / 2) (b := 3 * r / 2)
    (R := |z|) (by positivity) (by linarith) (abs_nonneg z)
  have hd : ∀ (k : ℤ) (s : ℝ), s ∈ Ioo (r / 2) (3 * r / 2) →
      HasDerivAt (fun s' => Hderiv m s' (z + 4 * (k : ℝ))) (Hderiv (m + 2) s (z + 4 * (k : ℝ))) s :=
    fun k s hs => Hderiv_hasDerivAt_r m (by linarith [hs.1] : 0 < s) (z + 4 * (k : ℝ))
  have hnorm : ∀ (k : ℤ) (s : ℝ), s ∈ Ioo (r / 2) (3 * r / 2) →
      ‖Hderiv (m + 2) s (z + 4 * (k : ℝ))‖ ≤ M k :=
    fun k s hs => hbd k (s, z) ⟨⟨hs.1.le, hs.2.le⟩, ⟨neg_abs_le z, le_abs_self z⟩⟩
  unfold Theta4Deriv
  exact hasDerivAt_tsum_of_isPreconnected hM isOpen_Ioo isPreconnected_Ioo hd hnorm
    (by constructor <;> linarith : r ∈ Ioo (r / 2) (3 * r / 2))
    (summable_Theta4Deriv m hr z)
    (by constructor <;> linarith : r ∈ Ioo (r / 2) (3 * r / 2))

theorem Theta4_even (r z : ℝ) : Theta4 r (-z) = Theta4 r z := by
  unfold Theta4 DiplomEngine.thetaKernel
  have h := (Equiv.neg ℤ).tsum_eq (fun k : ℤ => DiplomEngine.heatKernel r (z + 4 * (k : ℝ)))
  rw [← h]
  refine tsum_congr fun k => ?_
  rw [← DiplomEngine.heatKernel_neg r (-z + 4 * (k : ℝ))]
  congr 1
  simp [Int.cast_neg]
  ring

theorem Theta4_periodic (r : ℝ) : Function.Periodic (Theta4 r) 4 :=
  DiplomEngine.thetaKernel_periodic 4 r

noncomputable def G (r x y : ℝ) : ℝ := Theta4 r (x - y) - Theta4 r (x + y + 2)

noncomputable def GderivX (m : ℕ) (r x y : ℝ) : ℝ :=
  Theta4Deriv m r (x - y) - Theta4Deriv m r (x + y + 2)

theorem G_eq_GderivX_zero {r : ℝ} (hr : 0 < r) (x y : ℝ) :
    G r x y = GderivX 0 r x y := by
  unfold G GderivX
  rw [Theta4_eq_Theta4Deriv_zero hr, Theta4_eq_Theta4Deriv_zero hr]

theorem G_symm {r : ℝ} (_hr : 0 < r) (x y : ℝ) : G r x y = G r y x := by
  unfold G
  rw [show y - x = -(x - y) by ring, Theta4_even, show y + x + 2 = x + y + 2 by ring]

theorem G_boundary_left {r : ℝ} (_hr : 0 < r) (y : ℝ) : G r (-1) y = 0 := by
  unfold G
  rw [show -1 + y + 2 = -(-1 - y) by ring, Theta4_even, sub_self]

theorem G_boundary_right {r : ℝ} (_hr : 0 < r) (y : ℝ) : G r 1 y = 0 := by
  unfold G
  have hp := Theta4_periodic r (1 + y - 2)
  have h1 : 1 + y - 2 + 4 = 1 + y + 2 := by ring
  have h2 : 1 + y - 2 = -(1 - y) := by ring
  rw [← h1, hp, h2, Theta4_even, sub_self]

theorem G_boundary_y_left {r : ℝ} (hr : 0 < r) (x : ℝ) : G r x (-1) = 0 := by
  rw [G_symm hr, G_boundary_left hr]

theorem G_boundary_y_right {r : ℝ} (hr : 0 < r) (x : ℝ) : G r x 1 = 0 := by
  rw [G_symm hr, G_boundary_right hr]

theorem GderivX_hasDerivAt_x (m : ℕ) {r : ℝ} (hr : 0 < r) (x y : ℝ) :
    HasDerivAt (fun x' => GderivX m r x' y) (GderivX (m + 1) r x y) x := by
  have h1 := (Theta4Deriv_hasDerivAt_z m hr (x - y)).comp x ((hasDerivAt_id x).sub_const y)
  have h2 := (Theta4Deriv_hasDerivAt_z m hr (x + y + 2)).comp x
    (((hasDerivAt_id x).add_const y).add_const 2)
  convert h1.sub h2 using 1
  · funext x'; rfl
  · simp [GderivX]

theorem GderivX_hasDerivAt_r (m : ℕ) {r : ℝ} (hr : 0 < r) (x y : ℝ) :
    HasDerivAt (fun s => GderivX m s x y) (GderivX (m + 2) r x y) r :=
  (Theta4Deriv_hasDerivAt_r m hr (x - y)).sub (Theta4Deriv_hasDerivAt_r m hr (x + y + 2))

theorem G_heat_equation_x {r : ℝ} (hr : 0 < r) (x y : ℝ) :
    deriv (fun s => G s x y) r = deriv (deriv (fun x' => G r x' y)) x := by
  have hr_eq : (fun s => G s x y) =ᶠ[𝓝 r] (fun s => GderivX 0 s x y) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact G_eq_GderivX_zero hs x y
  have hd_r : deriv (fun s => G s x y) r = GderivX 2 r x y := by
    rw [hr_eq.deriv_eq]
    exact (GderivX_hasDerivAt_r 0 hr x y).deriv
  have hx1 : deriv (fun x' => G r x' y) = fun x' => GderivX 1 r x' y := by
    funext x'
    rw [show (fun z => G r z y) = fun z => GderivX 0 r z y from funext fun z => G_eq_GderivX_zero hr z y]
    exact (GderivX_hasDerivAt_x 0 hr x' y).deriv
  rw [hd_r, hx1, (GderivX_hasDerivAt_x 1 hr x y).deriv]

theorem G_heat_equation_y {r : ℝ} (hr : 0 < r) (x y : ℝ) :
    deriv (fun s => G s x y) r = deriv (deriv (fun y' => G r x y')) y := by
  have heq_r : (fun s => G s x y) =ᶠ[𝓝 r] (fun s => G s y x) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact G_symm hs x y
  have heq_y : (fun y' => G r x y') = (fun y' => G r y' x) := funext fun y' => G_symm hr x y'
  rw [heq_r.deriv_eq, heq_y]
  exact G_heat_equation_x hr y x

theorem GderivX_continuousOn (m : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => GderivX m p.1 p.2.1 p.2.2)
      ((Ioi 0) ×ˢ univ) := by
  have hc1 : Continuous (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1 - p.2.2)) :=
    continuous_fst.prodMk (continuous_snd.fst.sub continuous_snd.snd)
  have hc2 : Continuous (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1 + p.2.2 + 2)) :=
    continuous_fst.prodMk ((continuous_snd.fst.add continuous_snd.snd).add continuous_const)
  have h1 : ContinuousOn ((fun q : ℝ × ℝ => Theta4Deriv m q.1 q.2) ∘
      fun p : ℝ × ℝ × ℝ => (p.1, p.2.1 - p.2.2)) ((Ioi 0) ×ˢ univ) :=
    (Theta4Deriv_continuousOn m).comp hc1.continuousOn (fun p hp => ⟨hp.1, trivial⟩)
  have h2 : ContinuousOn ((fun q : ℝ × ℝ => Theta4Deriv m q.1 q.2) ∘
      fun p : ℝ × ℝ × ℝ => (p.1, p.2.1 + p.2.2 + 2)) ((Ioi 0) ×ˢ univ) :=
    (Theta4Deriv_continuousOn m).comp hc2.continuousOn (fun p hp => ⟨hp.1, trivial⟩)
  exact h1.sub h2

end Rev129PeriodicTransmission
