import SingularPerturbation.MathlibBridge

open Real
namespace DiplomP2n
noncomputable def gS (u : ℕ → ℝ) (ε : ℝ) (n : ℕ) : ℝ :=
  Finset.sum (Finset.Ico 1 (n + 1)) (fun k => ε ^ k * u k)
noncomputable def gConv (u : ℕ → ℝ) (ε : ℝ) (n : ℕ) : ℝ :=
  Finset.sum (Finset.Ico 2 (n + 1)) (fun k =>
    Finset.sum (Finset.Ico 1 k) (fun i => ε ^ k * (u i * u (k - i))))
noncomputable def gT (u : ℕ → ℝ) (ε : ℝ) (n : ℕ) : ℝ :=
  Finset.sum (Finset.Ico 1 (n + 1)) (fun i =>
    Finset.sum (Finset.Ico 1 (n + 1)) (fun j =>
      if n + 1 ≤ i + j then ε ^ (i + j) * (u i * u j) else 0))
theorem low_eq_conv (u : ℕ → ℝ) (ε : ℝ) (n : ℕ) :
    Finset.sum (Finset.Ico 1 (n + 1)) (fun i =>
      Finset.sum (Finset.Ico 1 (n + 1)) (fun j =>
        if i + j ≤ n then ε ^ (i + j) * (u i * u j) else 0))
      = gConv u ε n := by
  induction n with
  | zero => simp [gConv]
  | succ n ih =>

    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1)]
    have htop : Finset.sum (Finset.Ico 1 (n + 1 + 1)) (fun j =>
        if (n + 1) + j ≤ n + 1 then ε ^ ((n + 1) + j) * (u (n + 1) * u j) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hlt : ¬ ((n + 1) + j ≤ n + 1) := by omega
      simp [hlt]
    rw [htop, add_zero]

    simp_rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1)]
    have htop2 : Finset.sum (Finset.Ico 1 (n + 1)) (fun i =>
        if i + (n + 1) ≤ n + 1 then ε ^ (i + (n + 1)) * (u i * u (n + 1)) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
      have hlt : ¬ (i + (n + 1) ≤ n + 1) := by omega
      simp [hlt]
    rw [Finset.sum_add_distrib, htop2, add_zero]

    have hsplit : ∀ i j : ℕ,
        (if i + j ≤ n + 1 then ε ^ (i + j) * (u i * u j) else 0)
          = (if i + j ≤ n then ε ^ (i + j) * (u i * u j) else 0)
            + (if i + j = n + 1 then ε ^ (i + j) * (u i * u j) else 0) := by
      intro i j
      by_cases h : i + j ≤ n
      · rw [ite_eq_left h, ite_eq_left (show i + j ≤ n + 1 by omega),
          ite_eq_right (show ¬ (i + j = n + 1) by omega), add_zero]
      · by_cases h2 : i + j = n + 1
        · rw [ite_eq_right h, ite_eq_left (show i + j ≤ n + 1 by omega),
            ite_eq_left h2, zero_add]
        · rw [ite_eq_right h, ite_eq_right (show ¬ (i + j ≤ n + 1) by omega),
            ite_eq_right h2, add_zero]
    have hstep : Finset.sum (Finset.Ico 1 (n + 1)) (fun i =>
        Finset.sum (Finset.Ico 1 (n + 1)) (fun j =>
          if i + j ≤ n + 1 then ε ^ (i + j) * (u i * u j) else 0))
        = Finset.sum (Finset.Ico 1 (n + 1)) (fun i =>
          Finset.sum (Finset.Ico 1 (n + 1)) (fun j =>
            (if i + j ≤ n then ε ^ (i + j) * (u i * u j) else 0)
            + (if i + j = n + 1 then ε ^ (i + j) * (u i * u j) else 0))) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact hsplit i j
    rw [hstep]
    simp_rw [Finset.sum_add_distrib]
    rw [ih]

    have hdiag : Finset.sum (Finset.Ico 1 (n + 1)) (fun i =>
        Finset.sum (Finset.Ico 1 (n + 1)) (fun j =>
          if i + j = n + 1 then ε ^ (i + j) * (u i * u j) else 0))
        = Finset.sum (Finset.Ico 1 (n + 1)) (fun i =>
            ε ^ (n + 1) * (u i * u (n + 1 - i))) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
      have hin : i < n + 1 := (Finset.mem_Ico.mp hi).2
      rw [Finset.sum_eq_single (n + 1 - i)]
      · have hsum : i + (n + 1 - i) = n + 1 := by omega
        simp [hsum]
      · intro j hj hjne
        have hne : i + j ≠ n + 1 := by
          intro heq
          exact hjne (by omega)
        simp [hne]
      · intro hmem
        exfalso
        exact hmem (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    rw [hdiag]
    unfold gConv
    by_cases hle : 2 ≤ n + 1
    · rw [Finset.sum_Ico_succ_top (a := 2) (b := n + 1) hle]
    · have hn0 : n = 0 := by omega
      subst hn0
      simp
theorem sum_sq_split (u : ℕ → ℝ) (ε : ℝ) (n : ℕ) :
    (gS u ε n) ^ 2 = gConv u ε n + gT u ε n := by
  rw [gS, sq, Finset.sum_mul_sum]
  have h1 : ∀ i j : ℕ, (ε ^ i * u i) * (ε ^ j * u j) = ε ^ (i + j) * (u i * u j) := by
    intro i j
    rw [pow_add]
    ring
  simp_rw [h1]
  have hsplit : ∀ i j : ℕ,
      ε ^ (i + j) * (u i * u j)
        = (if i + j ≤ n then ε ^ (i + j) * (u i * u j) else 0)
          + (if n + 1 ≤ i + j then ε ^ (i + j) * (u i * u j) else 0) := by
    intro i j
    by_cases h : i + j ≤ n
    · have h2 : ¬ (n + 1 ≤ i + j) := by omega
      rw [ite_eq_right h2, ite_eq_left h, add_zero]
    · have h2 : n + 1 ≤ i + j := by omega
      rw [ite_eq_left h2, ite_eq_right h, zero_add]
  have hstep : Finset.sum (Finset.Ico 1 (n + 1)) (fun i =>
      Finset.sum (Finset.Ico 1 (n + 1)) (fun j => ε ^ (i + j) * (u i * u j)))
      = Finset.sum (Finset.Ico 1 (n + 1)) (fun i =>
        Finset.sum (Finset.Ico 1 (n + 1)) (fun j =>
          (if i + j ≤ n then ε ^ (i + j) * (u i * u j) else 0)
          + (if n + 1 ≤ i + j then ε ^ (i + j) * (u i * u j) else 0))) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact hsplit i j
  rw [hstep]
  simp_rw [Finset.sum_add_distrib]
  rw [low_eq_conv]
  rfl
theorem sum_shift (d : ℕ → ℝ) (ε : ℝ) (n : ℕ) :
    Finset.sum (Finset.Ico 1 (n + 1)) (fun k => ε ^ k * d (k - 1))
      = ε * d 0 + ε * (Finset.sum (Finset.Ico 1 (n + 1)) (fun k => ε ^ k * d k))
        - ε ^ (n + 1) * d n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1)]
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1)]
    rw [ih]
    have hsub : n + 1 - 1 = n := by omega
    rw [hsub]
    ring
theorem general_residual (u : ℕ → ℝ → ℝ) (a b : ℝ → ℝ) (ε x : ℝ) (n : ℕ)
    (hd0 : DifferentiableAt ℝ (u 0) x)
    (hd : ∀ k, 1 ≤ k → k ≤ n → DifferentiableAt ℝ (u k) x)
    (hrec : ∀ k, 1 ≤ k → k ≤ n →
      a x * u k x
        = b x * (Finset.sum (Finset.Ico 1 k) (fun i => u i x * u (k - i) x))
          - deriv (u (k - 1)) x) :
    ε * deriv (fun y => u 0 y + gS (fun k => u k y) ε n) x
        + a x * gS (fun k => u k x) ε n
        - b x * (gS (fun k => u k x) ε n) ^ 2
      = ε ^ (n + 1) * deriv (u n) x - b x * gT (fun k => u k x) ε n := by

  have hderiv : deriv (fun y => u 0 y + gS (fun k => u k y) ε n) x
      = deriv (u 0) x + gS (fun k => deriv (u k) x) ε n := by
    have hsum : HasDerivAt (fun y => gS (fun k => u k y) ε n)
        (gS (fun k => deriv (u k) x) ε n) x := by
      have h := HasDerivAt.sum (u := Finset.Ico 1 (n + 1))
        (A := fun k y => ε ^ k * u k y)
        (A' := fun k => ε ^ k * deriv (u k) x)
        (fun k hk => ((hd k (Finset.mem_Ico.mp hk).1 (by
          have := (Finset.mem_Ico.mp hk).2; omega)).hasDerivAt).const_mul (ε ^ k))
      convert h using 1
      · funext y
        simp [gS]
      · simp [gS]
    have htot := (hd0.hasDerivAt).add hsum
    exact htot.deriv
  rw [hderiv]

  have hamul : a x * gS (fun k => u k x) ε n
      = b x * Finset.sum (Finset.Ico 1 (n + 1))
            (fun k => ε ^ k * (Finset.sum (Finset.Ico 1 k) (fun i => u i x * u (k - i) x)))
        - Finset.sum (Finset.Ico 1 (n + 1)) (fun k => ε ^ k * deriv (u (k - 1)) x) := by
    rw [gS, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkn : k ≤ n := by
      have := (Finset.mem_Ico.mp hk).2
      omega
    calc a x * (ε ^ k * u k x)
        = ε ^ k * (a x * u k x) := by ring
      _ = ε ^ k * (b x * (Finset.sum (Finset.Ico 1 k)
              (fun i => u i x * u (k - i) x)) - deriv (u (k - 1)) x) := by
            rw [hrec k hk1 hkn]
      _ = ε ^ k * (b x * (Finset.sum (Finset.Ico 1 k)
              (fun i => u i x * u (k - i) x))) - ε ^ k * deriv (u (k - 1)) x := by
            rw [mul_sub]
      _ = b x * (ε ^ k * (Finset.sum (Finset.Ico 1 k)
              (fun i => u i x * u (k - i) x))) - ε ^ k * deriv (u (k - 1)) x := by
            ring

  have hconv : Finset.sum (Finset.Ico 1 (n + 1))
      (fun k => ε ^ k * (Finset.sum (Finset.Ico 1 k) (fun i => u i x * u (k - i) x)))
      = gConv (fun k => u k x) ε n := by
    by_cases hn : n = 0
    · subst hn
      simp [gConv]
    · have hpos : 1 ≤ n := by omega
      rw [gConv]
      have hset : Finset.Ico 1 (n + 1) = insert 1 (Finset.Ico 2 (n + 1)) := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_insert]
        constructor
        · rintro ⟨h1, h2⟩
          rcases eq_or_lt_of_le h1 with h | h
          · left; omega
          · right; omega
        · rintro (h | ⟨h2, h3⟩)
          · omega
          · omega
      rw [hset, Finset.sum_insert (by simp)]
      have hzero : ε ^ 1 * (Finset.sum (Finset.Ico 1 1) (fun i => u i x * u (1 - i) x))
          = 0 := by simp
      rw [hzero, zero_add]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
  rw [hconv] at hamul

  have hshift := sum_shift (fun k => deriv (u k) x) ε n
  rw [sum_sq_split]
  rw [hamul, hshift]
  simp only [gS]
  ring
theorem gT_bound (u : ℕ → ℝ) (ε M : ℝ) (n : ℕ)
    (hε : |ε| ≤ 1) (hM : 0 ≤ M)
    (hU : ∀ k, 1 ≤ k → k ≤ n → |u k| ≤ M) :
    |gT u ε n| ≤ (n : ℝ) ^ 2 * M ^ 2 * |ε| ^ (n + 1) := by
  have hε0 : 0 ≤ |ε| := abs_nonneg ε
  have hc0 : 0 ≤ M ^ 2 * |ε| ^ (n + 1) := by positivity
  have hterm : ∀ i ∈ Finset.Ico 1 (n + 1), ∀ j ∈ Finset.Ico 1 (n + 1),
      |if n + 1 ≤ i + j then ε ^ (i + j) * (u i * u j) else 0|
        ≤ M ^ 2 * |ε| ^ (n + 1) := by
    intro i hi j hj
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have hin : i ≤ n := by have := (Finset.mem_Ico.mp hi).2; omega
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjn : j ≤ n := by have := (Finset.mem_Ico.mp hj).2; omega
    by_cases h : n + 1 ≤ i + j
    · rw [ite_eq_left h, abs_mul, abs_mul, abs_pow]
      have h1 : |ε| ^ (i + j) ≤ |ε| ^ (n + 1) :=
        pow_le_pow_of_le_one hε0 hε h
      have h2 : |u i| ≤ M := hU i hi1 hin
      have h3 : |u j| ≤ M := hU j hj1 hjn
      have h6 : |ε| ^ (i + j) * |u i| ≤ |ε| ^ (n + 1) * M :=
        mul_le_mul h1 h2 (abs_nonneg _) (pow_nonneg hε0 (n + 1))
      calc |ε| ^ (i + j) * (|u i| * |u j|)
          = (|ε| ^ (i + j) * |u i|) * |u j| := by ring
        _ ≤ (|ε| ^ (n + 1) * M) * M :=
            mul_le_mul h6 h3 (abs_nonneg _) (mul_nonneg (pow_nonneg hε0 (n + 1)) hM)
        _ = M ^ 2 * |ε| ^ (n + 1) := by ring
    · rw [ite_eq_right h, abs_zero]
      positivity
  rw [gT]
  calc |Finset.sum (Finset.Ico 1 (n + 1)) (fun i =>
        Finset.sum (Finset.Ico 1 (n + 1)) (fun j =>
          if n + 1 ≤ i + j then ε ^ (i + j) * (u i * u j) else 0))|
      ≤ Finset.sum (Finset.Ico 1 (n + 1)) (fun i =>
          |Finset.sum (Finset.Ico 1 (n + 1)) (fun j =>
            if n + 1 ≤ i + j then ε ^ (i + j) * (u i * u j) else 0)|) :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ Finset.sum (Finset.Ico 1 (n + 1)) (fun i =>
          Finset.sum (Finset.Ico 1 (n + 1)) (fun j =>
            |if n + 1 ≤ i + j then ε ^ (i + j) * (u i * u j) else 0|)) :=
        Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ Finset.sum (Finset.Ico 1 (n + 1)) (fun _ =>
          Finset.sum (Finset.Ico 1 (n + 1)) (fun _ => M ^ 2 * |ε| ^ (n + 1))) :=
        Finset.sum_le_sum (fun i hi =>
          Finset.sum_le_sum (fun j hj => hterm i hi j hj))
    _ = (n : ℝ) ^ 2 * M ^ 2 * |ε| ^ (n + 1) := by
        simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        have hsub : (n + 1 - 1 : ℕ) = n := by omega
        rw [hsub]
        ring
theorem general_residual_bound (u : ℕ → ℝ → ℝ) (a b : ℝ → ℝ) (ε x : ℝ) (n : ℕ)
    (hd0 : DifferentiableAt ℝ (u 0) x)
    (hd : ∀ k, 1 ≤ k → k ≤ n → DifferentiableAt ℝ (u k) x)
    (hrec : ∀ k, 1 ≤ k → k ≤ n →
      a x * u k x
        = b x * (Finset.sum (Finset.Ico 1 k) (fun i => u i x * u (k - i) x))
          - deriv (u (k - 1)) x)
    (K M : ℝ) (hK : |deriv (u n) x| ≤ K) (hM : 0 ≤ M)
    (hU : ∀ k, 1 ≤ k → k ≤ n → |u k x| ≤ M) (hε : |ε| ≤ 1) :
    |ε * deriv (fun y => u 0 y + gS (fun k => u k y) ε n) x
        + a x * gS (fun k => u k x) ε n
        - b x * (gS (fun k => u k x) ε n) ^ 2|
      ≤ (K + |b x| * (n : ℝ) ^ 2 * M ^ 2) * |ε| ^ (n + 1) := by
  rw [general_residual u a b ε x n hd0 hd hrec]
  have hε0 : 0 ≤ |ε| ^ (n + 1) := pow_nonneg (abs_nonneg ε) _
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) hK
  have hb0 : 0 ≤ |b x| := abs_nonneg _
  have hT := gT_bound (fun k => u k x) ε M n hε hM hU
  have hT0 : 0 ≤ |gT (fun k => u k x) ε n| := abs_nonneg _
  calc |ε ^ (n + 1) * deriv (u n) x - b x * gT (fun k => u k x) ε n|
      ≤ |ε ^ (n + 1) * deriv (u n) x| + |b x * gT (fun k => u k x) ε n| :=
        abs_sub _ _
    _ = |ε| ^ (n + 1) * |deriv (u n) x| + |b x| * |gT (fun k => u k x) ε n| := by
        rw [abs_mul, abs_mul, abs_pow]
    _ ≤ |ε| ^ (n + 1) * K + |b x| * ((n : ℝ) ^ 2 * M ^ 2 * |ε| ^ (n + 1)) := by
        have h1 : |ε| ^ (n + 1) * |deriv (u n) x| ≤ |ε| ^ (n + 1) * K :=
          mul_le_mul_of_nonneg_left hK hε0
        have h2 : |b x| * |gT (fun k => u k x) ε n|
            ≤ |b x| * ((n : ℝ) ^ 2 * M ^ 2 * |ε| ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left hT hb0
        linarith
    _ = (K + |b x| * (n : ℝ) ^ 2 * M ^ 2) * |ε| ^ (n + 1) := by ring
theorem rec_of_div (u : ℕ → ℝ → ℝ) (a b : ℝ → ℝ) (x : ℝ) (k : ℕ)
    (ha : a x ≠ 0)
    (hk : u k x = (b x * (Finset.sum (Finset.Ico 1 k) (fun i => u i x * u (k - i) x))
        - deriv (u (k - 1)) x) / a x) :
    a x * u k x = b x * (Finset.sum (Finset.Ico 1 k) (fun i => u i x * u (k - i) x))
        - deriv (u (k - 1)) x := by
  rw [hk]
  field_simp [ha]
end DiplomP2n
