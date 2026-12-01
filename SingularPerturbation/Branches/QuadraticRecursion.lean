import SingularPerturbation.MathlibBridge

open Real
namespace DiplomP2r
noncomputable def quadCoeff (φ a b : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | 1 => fun x => -deriv φ x / a x
  | 2 => fun x =>
      (b x * (quadCoeff φ a b 1 x) ^ 2 - deriv (quadCoeff φ a b 1) x) / a x
  | 3 => fun x =>
      (2 * b x * quadCoeff φ a b 1 x * quadCoeff φ a b 2 x
        - deriv (quadCoeff φ a b 2) x) / a x
  | _ => fun _ => 0
noncomputable def quadComp (φ a b : ℝ → ℝ) (ε x : ℝ) : ℝ :=
  φ x + ε * quadCoeff φ a b 1 x + ε ^ 2 * quadCoeff φ a b 2 x
    + ε ^ 3 * quadCoeff φ a b 3 x
noncomputable def quadF (φ a b : ℝ → ℝ) (y x : ℝ) : ℝ :=
  -a x * (y - φ x) + b x * (y - φ x) ^ 2
theorem quad_comp_residual (φ a b : ℝ → ℝ) (ε x : ℝ)
    (hφ : DifferentiableAt ℝ φ x)
    (h1 : DifferentiableAt ℝ (quadCoeff φ a b 1) x)
    (h2 : DifferentiableAt ℝ (quadCoeff φ a b 2) x)
    (h3 : DifferentiableAt ℝ (quadCoeff φ a b 3) x)
    (ha : a x ≠ 0) :
    ε * deriv (quadComp φ a b ε) x - quadF φ a b (quadComp φ a b ε x) x
      = ε ^ 4 * (deriv (quadCoeff φ a b 3) x
          - b x * (2 * quadCoeff φ a b 1 x * quadCoeff φ a b 3 x
            + (quadCoeff φ a b 2 x) ^ 2))
        - b x * (2 * ε ^ 5 * quadCoeff φ a b 2 x * quadCoeff φ a b 3 x
            + ε ^ 6 * (quadCoeff φ a b 3 x) ^ 2) := by
  have hd : HasDerivAt (quadComp φ a b ε)
      (deriv φ x + ε * deriv (quadCoeff φ a b 1) x
        + ε ^ 2 * deriv (quadCoeff φ a b 2) x
        + ε ^ 3 * deriv (quadCoeff φ a b 3) x) x := by
    have h0 := hφ.hasDerivAt
    have h1' := (h1.hasDerivAt).const_mul ε
    have h2' := (h2.hasDerivAt).const_mul (ε ^ 2)
    have h3' := (h3.hasDerivAt).const_mul (ε ^ 3)
    have h := ((h0.add h1').add h2').add h3'
    have hfun : quadComp φ a b ε
        = fun y => ((φ y + ε * quadCoeff φ a b 1 y)
            + ε ^ 2 * quadCoeff φ a b 2 y) + ε ^ 3 * quadCoeff φ a b 3 y := rfl
    rw [hfun]
    convert h using 1
  rw [hd.deriv]

  have hy1 : a x * quadCoeff φ a b 1 x = -deriv φ x := by
    simp [quadCoeff]
    field_simp [ha]
  have hy2 : a x * quadCoeff φ a b 2 x
      = b x * (quadCoeff φ a b 1 x) ^ 2 - deriv (quadCoeff φ a b 1) x := by
    simp [quadCoeff]
    field_simp [ha]
  have hy3 : a x * quadCoeff φ a b 3 x
      = 2 * b x * quadCoeff φ a b 1 x * quadCoeff φ a b 2 x
        - deriv (quadCoeff φ a b 2) x := by
    simp [quadCoeff]
    field_simp [ha]
  have hφ' : deriv φ x = -a x * quadCoeff φ a b 1 x := by linarith [hy1]
  have h1' : deriv (quadCoeff φ a b 1) x
      = b x * (quadCoeff φ a b 1 x) ^ 2 - a x * quadCoeff φ a b 2 x := by linarith [hy2]
  have h2' : deriv (quadCoeff φ a b 2) x
      = 2 * b x * quadCoeff φ a b 1 x * quadCoeff φ a b 2 x
        - a x * quadCoeff φ a b 3 x := by linarith [hy3]
  unfold quadComp quadF
  rw [hφ', h1', h2']
  ring
noncomputable def qcoeff (φ a b : ℝ → ℝ) (k : ℕ) : ℝ → ℝ :=
  Nat.strongRecOn k (fun k ih =>
    match k with
    | 0 => fun _ => 0
    | 1 => fun x => -deriv φ x / a x
    | k+2 => fun x =>
        (b x * (Finset.sum (Finset.Ico 1 (k+2)) (fun i =>
            if _h : i < k+2 ∧ 1 ≤ i then
              ih i _h.1 x * ih (k+2 - i) (by omega) x
            else 0))
          - deriv (ih (k+1) (by omega)) x) / a x)
theorem qcoeff_eq (φ a b : ℝ → ℝ) (k : ℕ) :
    qcoeff φ a b k =
      (match k with
       | 0 => fun _ => 0
       | 1 => fun x => -deriv φ x / a x
       | k+2 => fun x =>
          (b x * (Finset.sum (Finset.Ico 1 (k+2)) (fun i =>
              if _h : i < k+2 ∧ 1 ≤ i then
                qcoeff φ a b i x * qcoeff φ a b (k+2 - i) x
              else 0))
            - deriv (qcoeff φ a b (k+1)) x) / a x) := by
  unfold qcoeff
  rw [Nat.strongRecOn_eq]
  split <;> rfl
theorem qcoeff_zero (φ a b : ℝ → ℝ) (x : ℝ) : qcoeff φ a b 0 x = 0 := by
  rw [qcoeff_eq]
theorem qcoeff_one (φ a b : ℝ → ℝ) (x : ℝ) :
    qcoeff φ a b 1 x = -deriv φ x / a x := by
  rw [qcoeff_eq]
theorem qcoeff_two (φ a b : ℝ → ℝ) (x : ℝ) :
    qcoeff φ a b 2 x =
      (b x * (qcoeff φ a b 1 x * qcoeff φ a b 1 x) - deriv (qcoeff φ a b 1) x) / a x := by
  rw [qcoeff_eq]; simp
theorem sum_sq_eq_double_sum (f : ℕ → ℝ) (n : ℕ) :
    (Finset.sum (Finset.range n) f) ^ 2
      = Finset.sum (Finset.range n) (fun i =>
          Finset.sum (Finset.range n) (fun j => f i * f j)) := by
  rw [sq, Finset.sum_mul_sum]
theorem sum_sq_Ico (u : ℕ → ℝ) (ε : ℝ) (n : ℕ) :
    (Finset.sum (Finset.Ico 1 (n + 1)) (fun k => ε ^ k * u k)) ^ 2
      = Finset.sum (Finset.Ico 1 (n + 1)) (fun i =>
          Finset.sum (Finset.Ico 1 (n + 1)) (fun j => ε ^ (i + j) * (u i * u j))) := by
  rw [sq, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_add]
  ring
