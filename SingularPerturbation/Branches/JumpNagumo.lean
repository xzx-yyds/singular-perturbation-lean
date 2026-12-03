/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.MathlibBridge
import SingularPerturbation.Nagumo.FunctionBarriers
import SingularPerturbation.Nagumo.JumpComparison
import SingularPerturbation.Nagumo.JumpExistence
import SingularPerturbation.Nagumo.Linear
import SingularPerturbation.Nagumo.Monotone

open Real MeasureTheory Filter Set
open scoped Topology intervalIntegral
namespace DiplomP2q
theorem bvpSol_lipschitz (q1 q2 : ℝ → ℝ) (hq1 : Continuous q1) (hq2 : Continuous q2)
    (u0 u1 C : ℝ) (hC : 0 ≤ C)
    (hq : ∀ x ∈ Set.Icc (0:ℝ) 1, |q1 x - q2 x| ≤ C) :
    ∀ x ∈ Set.Icc (0:ℝ) 1, |bvpSol q1 u0 u1 x - bvpSol q2 u0 u1 x| ≤ 2 * C := by
  intro x hx
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x ≤ 1 := hx.2
  let d : ℝ → ℝ := fun s => q1 s - q2 s
  have hd : Continuous d := hq1.sub hq2

  have hA : (∫ s in 0..x, q1 s) - (∫ s in 0..x, q2 s) = ∫ s in 0..x, d s := by
    rw [← intervalIntegral.integral_sub (hq1.intervalIntegrable (μ := volume) 0 x) (hq2.intervalIntegrable (μ := volume) 0 x)]
  have hB : (∫ s in 0..x, s * q1 s) - (∫ s in 0..x, s * q2 s)
      = ∫ s in 0..x, s * d s := by
    have h := intervalIntegral.integral_sub
      ((continuous_id.mul hq1 : Continuous fun s : ℝ => s * q1 s).intervalIntegrable (μ := volume) 0 x)
      ((continuous_id.mul hq2 : Continuous fun s : ℝ => s * q2 s).intervalIntegrable (μ := volume) 0 x)
    convert h.symm using 1
    congr 1
    simp [d, Pi.mul_apply]
    ring
  have hCc : (∫ s in 0..1, (1 - s) * q1 s) - (∫ s in 0..1, (1 - s) * q2 s)
      = ∫ s in 0..1, (1 - s) * d s := by
    have h := intervalIntegral.integral_sub
      (((continuous_const.sub continuous_id).mul hq1 : Continuous fun s : ℝ => (1 - s) * q1 s).intervalIntegrable (μ := volume) 0 1)
      (((continuous_const.sub continuous_id).mul hq2 : Continuous fun s : ℝ => (1 - s) * q2 s).intervalIntegrable (μ := volume) 0 1)
    convert h.symm using 1
    congr 1
    simp [d, Pi.mul_apply]
    ring
  have hdiff : bvpSol q1 u0 u1 x - bvpSol q2 u0 u1 x
      = x * (∫ s in 0..x, d s) - (∫ s in 0..x, s * d s)
        - x * (∫ s in 0..1, (1 - s) * d s) := by
    unfold bvpSol
    linear_combination x * hA - hB - x * hCc

  have hdC : ∀ s ∈ Set.Icc (0:ℝ) x, |d s| ≤ C := by
    intro s hs
    have hs01 : s ∈ Set.Icc (0:ℝ) 1 := ⟨hs.1, le_trans hs.2 hx1⟩
    simpa [d] using hq s hs01
  have h1 : |x * (∫ s in 0..x, d s)| ≤ C := by
    have hI : |∫ s in 0..x, d s| ≤ C * x := by
      have h := hd
      have h1' : |∫ s in 0..x, d s| ≤ ∫ s in 0..x, |d s| := by
        simpa [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := 0) (b := x)
            (f := d) hx0
      have h2' : (∫ s in 0..x, |d s|) ≤ ∫ s in 0..x, C := by
        apply intervalIntegral.integral_mono_on hx0
        · exact (continuous_abs.comp hd).intervalIntegrable (μ := volume) 0 x
        · exact (continuous_const : Continuous fun _ : ℝ => C).intervalIntegrable (μ := volume) 0 x
        · intro s hs; exact hdC s hs
      have h3' : (∫ s in 0..x, C) = C * x := by simp [mul_comm]
      linarith
    rw [abs_mul, abs_of_nonneg hx0]
    have : x * |∫ s in 0..x, d s| ≤ x * (C * x) :=
      mul_le_mul_of_nonneg_left hI hx0
    have hx2 : x * (C * x) ≤ C := by
      have hxx : x ^ 2 ≤ 1 := by nlinarith [hx0, hx1]
      nlinarith [hxx, hC]
    linarith
  have h2 : |∫ s in 0..x, s * d s| ≤ C / 2 := by
    have hI : |∫ s in 0..x, s * d s| ≤ ∫ s in 0..x, |s * d s| := by
      simpa [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := 0) (b := x)
          (f := fun s => s * d s) hx0
    have h2' : (∫ s in 0..x, |s * d s|) ≤ ∫ s in 0..x, (s * C) := by
      apply intervalIntegral.integral_mono_on hx0
      · exact (continuous_abs.comp (continuous_id.mul hd)).intervalIntegrable (μ := volume) 0 x
      · exact (continuous_id.mul (continuous_const : Continuous fun _ : ℝ => C)).intervalIntegrable (μ := volume) 0 x
      · intro s hs
        rw [abs_mul, abs_of_nonneg hs.1]
        exact mul_le_mul_of_nonneg_left (hdC s hs) hs.1
    have h3' : (∫ s in 0..x, s * C) = C * x ^ 2 / 2 := by
      rw [intervalIntegral.integral_mul_const C (fun s : ℝ => s)]
      have hid : (∫ s in 0..x, s) = x ^ 2 / 2 := by simp
      rw [hid]
      ring
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx0, hx1]
    nlinarith [h3', hx2, hC]
  have h3 : |x * (∫ s in 0..1, (1 - s) * d s)| ≤ C / 2 := by
    have hI : |∫ s in 0..1, (1 - s) * d s| ≤ C / 2 := by
      have h1' : |∫ s in 0..1, (1 - s) * d s| ≤ ∫ s in 0..1, |(1 - s) * d s| := by
        simpa [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := 0) (b := 1)
            (f := fun s => (1 - s) * d s) (by norm_num)
      have h2' : (∫ s in 0..1, |(1 - s) * d s|) ≤ ∫ s in 0..1, ((1 - s) * C) := by
        apply intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
        · exact (continuous_abs.comp ((continuous_const.sub continuous_id).mul hd)).intervalIntegrable (μ := volume) 0 1
        · exact ((continuous_const.sub continuous_id).mul (continuous_const : Continuous fun _ : ℝ => C)).intervalIntegrable (μ := volume) 0 1
        · intro s hs
          rw [abs_mul, abs_of_nonneg (by linarith [hs.1, hs.2])]
          exact mul_le_mul_of_nonneg_left
            (by
              have hs01 : s ∈ Set.Icc (0:ℝ) 1 := hs
              simpa [d] using hq s hs01)
            (by linarith [hs.2])
      have h3' : (∫ s in 0..1, (1 - s) * C) = C / 2 := by
        rw [intervalIntegral.integral_mul_const C (fun s : ℝ => 1 - s)]
        have hid : (∫ s in 0..1, (1 - s)) = 1 / 2 := by
          have h1 : (∫ s in (0:ℝ)..1, (1:ℝ)) = 1 := by simp
          have h2 : (∫ s in (0:ℝ)..1, s) = 1 / 2 := by simp
          have hsub := intervalIntegral.integral_sub (a := (0:ℝ)) (b := 1)
            (f := fun _ : ℝ => (1:ℝ)) (g := fun s : ℝ => s)
            (continuous_const.intervalIntegrable (μ := volume) 0 1)
            (continuous_id.intervalIntegrable (μ := volume) 0 1)
          rw [hsub, h1, h2]
          norm_num
        rw [hid]
        ring
      linarith
    rw [abs_mul, abs_of_nonneg hx0]
    have : x * |∫ s in 0..1, (1 - s) * d s| ≤ 1 * (C / 2) := by
      have hle : x * |∫ s in 0..1, (1 - s) * d s| ≤ x * (C / 2) :=
        mul_le_mul_of_nonneg_left hI hx0
      nlinarith [hx1, hC]
    linarith
  rw [hdiff]
  have habs : |x * (∫ s in 0..x, d s) - (∫ s in 0..x, s * d s)
      - x * (∫ s in 0..1, (1 - s) * d s)|
      ≤ |x * (∫ s in 0..x, d s)| + |∫ s in 0..x, s * d s|
        + |x * (∫ s in 0..1, (1 - s) * d s)| := by
    have h1' : |x * (∫ s in 0..x, d s) - (∫ s in 0..x, s * d s)
        - x * (∫ s in 0..1, (1 - s) * d s)|
        ≤ |x * (∫ s in 0..x, d s) - (∫ s in 0..x, s * d s)|
          + |x * (∫ s in 0..1, (1 - s) * d s)| := by
      have := abs_sub_le (x * (∫ s in 0..x, d s) - (∫ s in 0..x, s * d s)) 0
        (x * (∫ s in 0..1, (1 - s) * d s))
      simpa using this
    have h2' : |x * (∫ s in 0..x, d s) - (∫ s in 0..x, s * d s)|
        ≤ |x * (∫ s in 0..x, d s)| + |∫ s in 0..x, s * d s| := by
      have := abs_sub_le (x * (∫ s in 0..x, d s)) 0 (∫ s in 0..x, s * d s)
      simpa using this
    linarith
  linarith
end DiplomP2q
namespace DiplomP2t
theorem monotone_tendsto_iSup {u : ℕ → ℝ} (hmono : Monotone u)
    (hbdd : BddAbove (Set.range u)) :
    Tendsto u atTop (𝓝 (⨆ k, u k)) :=
  tendsto_atTop_ciSup hmono hbdd
theorem monotone_iteration_fixed_point (T : ℝ → ℝ) (hT : Continuous T)
    (u : ℕ → ℝ) (hmono : Monotone u) (hbdd : BddAbove (Set.range u))
    (hiter : ∀ k, u (k + 1) = T (u k)) :
    T (⨆ k, u k) = ⨆ k, u k := by
  have hlim : Tendsto u atTop (𝓝 (⨆ k, u k)) := tendsto_atTop_ciSup hmono hbdd
  have hshift : Tendsto (fun k : ℕ => u (k + 1)) atTop (𝓝 (⨆ k, u k)) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hTlim : Tendsto (fun k : ℕ => T (u k)) atTop (𝓝 (T (⨆ k, u k))) :=
    (hT.tendsto (⨆ k, u k)).comp hlim
  have hcongr : (fun k : ℕ => u (k + 1)) = fun k => T (u k) := funext hiter
  rw [hcongr] at hshift
  exact tendsto_nhds_unique hTlim hshift
theorem antitone_iteration_fixed_point (T : ℝ → ℝ) (hT : Continuous T)
    (u : ℕ → ℝ) (hiter : ∀ k, u (k + 1) = T (u k))
    (heven_mono : Monotone (fun k => u (2 * k)))
    (heven_bdd : BddAbove (Set.range (fun k => u (2 * k))))
    (hodd_anti : Antitone (fun k => u (2 * k + 1)))
    (hodd_bdd : BddBelow (Set.range (fun k => u (2 * k + 1))))
    (hsame : ⨆ k, u (2 * k) = ⨅ k, u (2 * k + 1)) :
    T (⨆ k, u (2 * k)) = ⨆ k, u (2 * k) := by
  let e : ℕ → ℝ := fun k => u (2 * k)
  let o : ℕ → ℝ := fun k => u (2 * k + 1)
  have he : Tendsto e atTop (𝓝 (⨆ k, e k)) := tendsto_atTop_ciSup heven_mono heven_bdd
  have ho : Tendsto o atTop (𝓝 (⨅ k, o k)) := tendsto_atTop_ciInf hodd_anti hodd_bdd
  have ho' : Tendsto o atTop (𝓝 (⨆ k, e k)) := by
    rw [hsame]
    exact ho
  have hTlim : Tendsto (fun k => T (o k)) atTop (𝓝 (T (⨆ k, e k))) :=
    (hT.tendsto (⨆ k, e k)).comp ho'
  have heshift : Tendsto (fun k => e (k + 1)) atTop (𝓝 (⨆ k, e k)) :=
    he.comp (tendsto_add_atTop_nat 1)
  have hcongr : (fun k => e (k + 1)) = fun k => T (o k) := by
    funext k
    simp only [e, o]
    have h : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
    rw [h, hiter]
  rw [hcongr] at heshift
  exact tendsto_nhds_unique hTlim heshift
theorem antitone_comp_self_monotone {S : ℝ → ℝ} (hS : Antitone S) : Monotone (S ∘ S) :=
  fun _ _ hab => hS (hS hab)
theorem two_step_monotone {T f : ℝ → ℝ} (hT : Antitone T) (hf : Monotone f) :
    Monotone ((T ∘ f) ∘ (T ∘ f)) := by
  have hS : Antitone (T ∘ f) := fun _ _ hab => hT (hf hab)
  exact antitone_comp_self_monotone hS
theorem monotone_iteration_exists_fixed_point
    (S : ℝ → ℝ) (hS : Monotone S) (hSc : Continuous S)
    (α β : ℝ) (hαβ : α ≤ β) (hα : α ≤ S α) (hβ : S β ≤ β) :
    ∃ L, α ≤ L ∧ L ≤ β ∧ S L = L := by
  let u : ℕ → ℝ := fun k => Nat.rec α (fun _ x => S x) k
  have hu0 : u 0 = α := rfl
  have hus : ∀ k, u (k + 1) = S (u k) := fun k => rfl
  have hbdd_range : ∀ k, α ≤ u k ∧ u k ≤ β := by
    intro k
    induction k with
    | zero => exact ⟨le_rfl, hαβ⟩
    | succ k ih =>
        constructor
        · calc α ≤ S α := hα
            _ ≤ S (u k) := hS ih.1
            _ = u (k + 1) := (hus k).symm
        · calc u (k + 1) = S (u k) := hus k
            _ ≤ S β := hS ih.2
            _ ≤ β := hβ
  have hstep : ∀ k, u k ≤ u (k + 1) := by
    intro k
    induction k with
    | zero =>
        calc u 0 = α := hu0
          _ ≤ S α := hα
          _ = u 1 := (hus 0).symm
    | succ k ih =>
        calc u (k + 1) = S (u k) := hus k
          _ ≤ S (u (k + 1)) := hS ih
          _ = u (k + 2) := (hus (k + 1)).symm
  have hmono : Monotone u := monotone_nat_of_le_succ hstep
  have hbdd : BddAbove (Set.range u) :=
    ⟨β, by rintro _ ⟨k, rfl⟩; exact (hbdd_range k).2⟩
  have hfix := monotone_iteration_fixed_point S hSc u hmono hbdd hus
  refine ⟨⨆ k, u k, ?_, ?_, hfix⟩
  · have h1 : u 0 ≤ ⨆ k, u k := le_ciSup hbdd 0
    linarith [hu0]
  · exact ciSup_le (fun k => (hbdd_range k).2)
theorem nagumo_iteration_existence
    (T q : ℝ → ℝ) (hTanti : Antitone T) (hqanti : Antitone q)
    (hTcont : Continuous T) (hqcont : Continuous q)
    (α β : ℝ) (hαβ : α ≤ β) (hα : α ≤ T (q α)) (hβ : T (q β) ≤ β) :
    ∃ L, α ≤ L ∧ L ≤ β ∧ T (q L) = L := by
  have hS : Monotone (T ∘ q) := fun a b hab => hTanti (hqanti hab)
  have hSc : Continuous (T ∘ q) := hTcont.comp hqcont
  obtain ⟨L, h1, h2, h3⟩ :=
    monotone_iteration_exists_fixed_point (T ∘ q) hS hSc α β hαβ hα hβ
  exact ⟨L, h1, h2, h3⟩
end DiplomP2t
namespace DiplomP2nag
theorem q_antitone (f : ℝ → ℝ) (L c : ℝ)
    (hLip : ∀ a b, |f a - f b| ≤ L * |a - b|) (hc : L ≤ c) :
    Antitone (fun v => f v - c * v) := by
  intro a b hab
  have h1 := hLip a b
  have habs : |a - b| = b - a := by
    rw [abs_of_nonpos (by linarith)]
    ring
  rw [habs] at h1
  have h2 : f b - f a ≤ L * (b - a) := by
    have h := (abs_le.mp h1).1
    linarith
  have h3 : L * (b - a) ≤ c * (b - a) := mul_le_mul_of_nonneg_right hc (by linarith)
  show f b - c * b ≤ f a - c * a
  nlinarith
theorem lipschitz_continuous (f : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hLip : ∀ a b, |f a - f b| ≤ L * |a - b|) :
    Continuous f := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / (L + 1), by positivity, ?_⟩
  intro y hy
  simp only [Real.dist_eq] at hy ⊢
  have h1 : |f y - f x| = |f x - f y| := abs_sub_comm _ _
  rw [h1]
  have h2 : |f x - f y| ≤ L * |x - y| := hLip x y
  have hy' : |x - y| < ε / (L + 1) := by
    rw [abs_sub_comm]
    exact hy
  have h3 : L * |x - y| ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hy'.le hL
  have h5 : L * (ε / (L + 1)) < ε := by
    have hLp : 0 < L + 1 := by linarith
    have hratio : L / (L + 1) < 1 := by
      rw [div_lt_one hLp]
      linarith
    have hid : L * (ε / (L + 1)) = (L / (L + 1)) * ε := by
      field_simp
    rw [hid]
    exact mul_lt_of_lt_one_left hε hratio
  linarith
theorem q_continuous (f : ℝ → ℝ) (L c : ℝ) (hL : 0 ≤ L)
    (hLip : ∀ a b, |f a - f b| ≤ L * |a - b|) :
    Continuous (fun v => f v - c * v) :=
  (lipschitz_continuous f L hL hLip).sub (continuous_const.mul continuous_id)
theorem nagumo_concrete (f : ℝ → ℝ) (L c : ℝ) (hL : 0 ≤ L)
    (hLip : ∀ a b, |f a - f b| ≤ L * |a - b|) (hc : L ≤ c)
    (T : ℝ → ℝ) (hTanti : Antitone T) (hTcont : Continuous T)
    (α β : ℝ) (hαβ : α ≤ β) (hα : α ≤ T (f α - c * α)) (hβ : T (f β - c * β) ≤ β) :
    ∃ v, α ≤ v ∧ v ≤ β ∧ T (f v - c * v) = v := by
  have hqanti : Antitone (fun v => f v - c * v) := q_antitone f L c hLip hc
  have hqcont : Continuous (fun v => f v - c * v) := q_continuous f L c hL hLip
  exact DiplomP2t.nagumo_iteration_existence T (fun v => f v - c * v)
    hTanti hqanti hTcont hqcont α β hαβ hα hβ
theorem nagumo_linear_example :
    ∃ v : ℝ, 0 ≤ v ∧ v ≤ 3 ∧ (1 - (-v) / 2) = v := by
  have hLip : ∀ a b : ℝ, |(0:ℝ) - 0| ≤ 0 * |a - b| := by
    intro a b
    simp
  have hTcont : Continuous (fun w : ℝ => 1 - w / 2) := by fun_prop
  have hTanti : Antitone (fun w : ℝ => 1 - w / 2) := by
    intro a b hab
    show 1 - b / 2 ≤ 1 - a / 2
    linarith
  obtain ⟨v, h1, h2, h3⟩ := nagumo_concrete (fun _ => 0) 0 1 (by norm_num) hLip (by norm_num)
    (fun w => 1 - w / 2) hTanti hTcont 0 3 (by norm_num) (by norm_num) (by norm_num)
  exact ⟨v, h1, h2, by simpa using h3⟩
end DiplomP2nag
namespace DiplomP2iter
noncomputable def iter (q : ℝ → ℝ) (u0 u1 : ℝ) (u₀ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => u₀
  | (k + 1) => Tbvp q u0 u1 (iter q u0 u1 u₀ k)
theorem iter_continuous (q : ℝ → ℝ) (hq : Continuous q) (u0 u1 : ℝ)
    (u₀ : ℝ → ℝ) (hu₀ : Continuous u₀) :
    ∀ k, Continuous (iter q u0 u1 u₀ k) := by
  intro k
  induction k with
  | zero => exact hu₀
  | succ k ih => exact Tbvp_continuous q hq u0 u1 _ ih
theorem iter_step_bound (q : ℝ → ℝ) (L M : ℝ) (hL : 0 ≤ L)
    (hq : Continuous q) (hLip : ∀ a b, |q a - q b| ≤ L * |a - b|) (hM : 0 ≤ M)
    (u0 u1 : ℝ) (u₀ : ℝ → ℝ) (hu₀ : Continuous u₀)
    (hinit : ∀ x ∈ Set.Icc (0:ℝ) 1,
      |iter q u0 u1 u₀ 1 x - iter q u0 u1 u₀ 0 x| ≤ M) :
    ∀ k, ∀ x ∈ Set.Icc (0:ℝ) 1,
      |iter q u0 u1 u₀ (k + 1) x - iter q u0 u1 u₀ k x| ≤ M * (2 * L) ^ k := by
  intro k
  induction k with
  | zero => simpa using hinit
  | succ k ih =>
    intro x hx
    have hC : 0 ≤ L * (M * (2 * L) ^ k) := by positivity
    have hbound : ∀ y ∈ Set.Icc (0:ℝ) 1,
        |src q (iter q u0 u1 u₀ (k + 1)) y - src q (iter q u0 u1 u₀ k) y|
          ≤ L * (M * (2 * L) ^ k) := by
      intro y hy
      unfold src
      calc |q (iter q u0 u1 u₀ (k + 1) y) - q (iter q u0 u1 u₀ k y)|
          ≤ L * |iter q u0 u1 u₀ (k + 1) y - iter q u0 u1 u₀ k y| := hLip _ _
        _ ≤ L * (M * (2 * L) ^ k) := mul_le_mul_of_nonneg_left (ih y hy) hL
    have hcont1 : Continuous (iter q u0 u1 u₀ (k + 1)) :=
      iter_continuous q hq u0 u1 u₀ hu₀ (k + 1)
    have hcont0 : Continuous (iter q u0 u1 u₀ k) :=
      iter_continuous q hq u0 u1 u₀ hu₀ k
    have h2 := DiplomP2q.bvpSol_lipschitz
      (src q (iter q u0 u1 u₀ (k + 1))) (src q (iter q u0 u1 u₀ k))
      (hq.comp hcont1) (hq.comp hcont0) u0 u1 (L * (M * (2 * L) ^ k)) hC hbound x hx
    calc |iter q u0 u1 u₀ (k + 1 + 1) x - iter q u0 u1 u₀ (k + 1) x|
        = |DiplomP2q.bvpSol (src q (iter q u0 u1 u₀ (k + 1))) u0 u1 x
            - DiplomP2q.bvpSol (src q (iter q u0 u1 u₀ k)) u0 u1 x| := rfl
      _ ≤ 2 * (L * (M * (2 * L) ^ k)) := h2
      _ = M * (2 * L) ^ (k + 1) := by
          rw [pow_succ]
          ring
theorem geom_sum_Ico_le (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (n m : ℕ) :
    Finset.sum (Finset.Ico n m) (fun j => r ^ j) ≤ r ^ n / (1 - r) := by
  have hpos : 0 < 1 - r := by linarith
  by_cases h : m ≤ n
  · rw [Finset.Ico_eq_empty_of_le h, Finset.sum_empty]
    positivity
  · have hlt : n < m := by omega
    rw [Finset.sum_Ico_eq_sum_range]
    have hshift : ∀ k, r ^ (n + k) = r ^ n * r ^ k := fun k => by rw [pow_add]
    simp_rw [hshift]
    rw [← Finset.mul_sum]
    have hgeom : Finset.sum (Finset.range (m - n)) (fun k => r ^ k) ≤ 1 / (1 - r) := by
      have hne : r ≠ 1 := by linarith
      rw [geom_sum_eq hne]
      have h2 : (r ^ (m - n) - 1) / (r - 1) = (1 - r ^ (m - n)) / (1 - r) := by
        field_simp
        ring
      rw [h2]
      have hnum : 1 - r ^ (m - n) ≤ 1 := by
        have := pow_nonneg h0 (m - n)
        linarith
      exact div_le_div_of_nonneg_right hnum hpos.le
    calc r ^ n * Finset.sum (Finset.range (m - n)) (fun k => r ^ k)
        ≤ r ^ n * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hgeom (pow_nonneg h0 n)
      _ = r ^ n / (1 - r) := by ring
theorem iter_tail_sum (q : ℝ → ℝ) (L M : ℝ) (hL : 0 ≤ L)
    (hq : Continuous q) (hLip : ∀ a b, |q a - q b| ≤ L * |a - b|) (hM : 0 ≤ M)
    (u0 u1 : ℝ) (u₀ : ℝ → ℝ) (hu₀ : Continuous u₀)
    (hinit : ∀ x ∈ Set.Icc (0:ℝ) 1,
      |iter q u0 u1 u₀ 1 x - iter q u0 u1 u₀ 0 x| ≤ M) :
    ∀ m n, n ≤ m → ∀ x ∈ Set.Icc (0:ℝ) 1,
      |iter q u0 u1 u₀ m x - iter q u0 u1 u₀ n x|
        ≤ M * Finset.sum (Finset.Ico n m) (fun j => (2 * L) ^ j) := by
  intro m
  induction m with
  | zero =>
    intro n hn x hx
    have hn0 : n = 0 := by omega
    subst hn0
    simp
  | succ m ih =>
    intro n hn x hx
    rcases eq_or_lt_of_le hn with h | h
    · subst h
      simp
    · have hnm : n ≤ m := by omega
      have h1 := ih n hnm x hx
      have h2 := iter_step_bound q L M hL hq hLip hM u0 u1 u₀ hu₀ hinit m x hx
      have hsum := Finset.sum_Ico_succ_top hnm (fun j => (2 * L) ^ j)
      calc |iter q u0 u1 u₀ (m + 1) x - iter q u0 u1 u₀ n x|
          ≤ |iter q u0 u1 u₀ (m + 1) x - iter q u0 u1 u₀ m x|
            + |iter q u0 u1 u₀ m x - iter q u0 u1 u₀ n x| := abs_sub_le _ _ _
        _ ≤ M * (2 * L) ^ m + M * Finset.sum (Finset.Ico n m) (fun j => (2 * L) ^ j) := by
            linarith
        _ = M * Finset.sum (Finset.Ico n (m + 1)) (fun j => (2 * L) ^ j) := by
            rw [hsum]
            ring
theorem iter_tail_bound (q : ℝ → ℝ) (L M : ℝ) (hL : 0 ≤ L) (hr : 2 * L < 1)
    (hq : Continuous q) (hLip : ∀ a b, |q a - q b| ≤ L * |a - b|) (hM : 0 ≤ M)
    (u0 u1 : ℝ) (u₀ : ℝ → ℝ) (hu₀ : Continuous u₀)
    (hinit : ∀ x ∈ Set.Icc (0:ℝ) 1,
      |iter q u0 u1 u₀ 1 x - iter q u0 u1 u₀ 0 x| ≤ M) :
    ∀ m n, n ≤ m → ∀ x ∈ Set.Icc (0:ℝ) 1,
      |iter q u0 u1 u₀ m x - iter q u0 u1 u₀ n x| ≤ M * (2 * L) ^ n / (1 - 2 * L) := by
  intro m n hnm x hx
  have h0 : 0 ≤ 2 * L := by linarith
  have h := iter_tail_sum q L M hL hq hLip hM u0 u1 u₀ hu₀ hinit m n hnm x hx
  have hg := geom_sum_Ico_le (2 * L) h0 hr n m
  calc |iter q u0 u1 u₀ m x - iter q u0 u1 u₀ n x|
      ≤ M * Finset.sum (Finset.Ico n m) (fun j => (2 * L) ^ j) := h
    _ ≤ M * ((2 * L) ^ n / (1 - 2 * L)) := mul_le_mul_of_nonneg_left hg hM
    _ = M * (2 * L) ^ n / (1 - 2 * L) := by ring
theorem iter_cauchy (q : ℝ → ℝ) (L M : ℝ) (hL : 0 ≤ L) (hr : 2 * L < 1)
    (hq : Continuous q) (hLip : ∀ a b, |q a - q b| ≤ L * |a - b|) (hM : 0 ≤ M)
    (u0 u1 : ℝ) (u₀ : ℝ → ℝ) (hu₀ : Continuous u₀)
    (hinit : ∀ x ∈ Set.Icc (0:ℝ) 1,
      |iter q u0 u1 u₀ 1 x - iter q u0 u1 u₀ 0 x| ≤ M) :
    ∀ x ∈ Set.Icc (0:ℝ) 1, CauchySeq (fun k => iter q u0 u1 u₀ k x) := by
  intro x hx
  have h0 : 0 ≤ 2 * L := by linarith
  have hden : 0 < 1 - 2 * L := by linarith
  have htend : Tendsto (fun n : ℕ => M * (2 * L) ^ n / (1 - 2 * L)) atTop (𝓝 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one h0 hr
    have h2 := (h1.const_mul M).div_const (1 - 2 * L)
    simpa [mul_div_assoc] using h2
  rw [Metric.cauchySeq_iff]
  intro ε hε
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend ε hε
  refine ⟨N, ?_⟩
  intro m hm n hn
  rw [Real.dist_eq]
  by_cases hnm : n ≤ m
  · have hb := iter_tail_bound q L M hL hr hq hLip hM u0 u1 u₀ hu₀ hinit m n hnm x hx
    have hmono : (2 * L) ^ n ≤ (2 * L) ^ N := pow_le_pow_of_le_one h0 hr.le hn
    have hb2 : M * (2 * L) ^ n / (1 - 2 * L) ≤ M * (2 * L) ^ N / (1 - 2 * L) := by
      apply div_le_div_of_nonneg_right _ hden.le
      exact mul_le_mul_of_nonneg_left hmono hM
    have hN' : M * (2 * L) ^ N / (1 - 2 * L) < ε := by
      have := hN N le_rfl
      rw [Real.dist_eq] at this
      rwa [sub_zero, abs_of_nonneg (by positivity)] at this
    linarith
  · have hmn2 : m ≤ n := by omega
    have hb := iter_tail_bound q L M hL hr hq hLip hM u0 u1 u₀ hu₀ hinit n m hmn2 x hx
    have hmono : (2 * L) ^ m ≤ (2 * L) ^ N := pow_le_pow_of_le_one h0 hr.le hm
    have hb2 : M * (2 * L) ^ m / (1 - 2 * L) ≤ M * (2 * L) ^ N / (1 - 2 * L) := by
      apply div_le_div_of_nonneg_right _ hden.le
      exact mul_le_mul_of_nonneg_left hmono hM
    have hN' : M * (2 * L) ^ N / (1 - 2 * L) < ε := by
      have := hN N le_rfl
      rw [Real.dist_eq] at this
      rwa [sub_zero, abs_of_nonneg (by positivity)] at this
    rw [abs_sub_comm]
    linarith
end DiplomP2iter
namespace DiplomP2lim
open DiplomP2iter
noncomputable def ulim (q : ℝ → ℝ) (u0 u1 : ℝ) (u₀ : ℝ → ℝ)
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, CauchySeq (fun k => iter q u0 u1 u₀ k x))
    (x : ℝ) : ℝ :=
  if hx : x ∈ Set.Icc (0:ℝ) 1 then
    Classical.choose (cauchySeq_tendsto_of_complete (h x hx))
  else u0
theorem ulim_tendsto (q : ℝ → ℝ) (u0 u1 : ℝ) (u₀ : ℝ → ℝ)
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, CauchySeq (fun k => iter q u0 u1 u₀ k x))
    (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun k => iter q u0 u1 u₀ k x) atTop
      (𝓝 (ulim q u0 u1 u₀ h x)) := by
  unfold ulim
  rw [dite_eq_left hx]
  exact Classical.choose_spec (cauchySeq_tendsto_of_complete (h x hx))
theorem ulim_uniform_bound (q : ℝ → ℝ) (L M : ℝ) (hL : 0 ≤ L) (hr : 2 * L < 1)
    (hq : Continuous q) (hLip : ∀ a b, |q a - q b| ≤ L * |a - b|) (hM : 0 ≤ M)
    (u0 u1 : ℝ) (u₀ : ℝ → ℝ) (hu₀ : Continuous u₀)
    (hinit : ∀ x ∈ Set.Icc (0:ℝ) 1,
      |iter q u0 u1 u₀ 1 x - iter q u0 u1 u₀ 0 x| ≤ M)
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, CauchySeq (fun k => iter q u0 u1 u₀ k x))
    (n : ℕ) :
    ∀ x ∈ Set.Icc (0:ℝ) 1,
      |ulim q u0 u1 u₀ h x - iter q u0 u1 u₀ n x| ≤ M * (2 * L) ^ n / (1 - 2 * L) := by
  intro x hx
  have ht := ulim_tendsto q u0 u1 u₀ h x hx
  have hev : ∀ᶠ m in atTop,
      |iter q u0 u1 u₀ m x - iter q u0 u1 u₀ n x| ≤ M * (2 * L) ^ n / (1 - 2 * L) := by
    filter_upwards [eventually_ge_atTop n] with m hm
    exact iter_tail_bound q L M hL hr hq hLip hM u0 u1 u₀ hu₀ hinit m n hm x hx
  have hsub : Tendsto (fun m => iter q u0 u1 u₀ m x - iter q u0 u1 u₀ n x) atTop
      (𝓝 (ulim q u0 u1 u₀ h x - iter q u0 u1 u₀ n x)) :=
    ht.sub (tendsto_const_nhds (x := iter q u0 u1 u₀ n x) (f := atTop))
  have hlim : Tendsto (fun m => |iter q u0 u1 u₀ m x - iter q u0 u1 u₀ n x|) atTop
      (𝓝 |ulim q u0 u1 u₀ h x - iter q u0 u1 u₀ n x|) := hsub.abs
  exact le_of_tendsto hlim hev
theorem ulim_continuousOn (q : ℝ → ℝ) (L M : ℝ) (hL : 0 ≤ L) (hr : 2 * L < 1)
    (hq : Continuous q) (hLip : ∀ a b, |q a - q b| ≤ L * |a - b|) (hM : 0 ≤ M)
    (u0 u1 : ℝ) (u₀ : ℝ → ℝ) (hu₀ : Continuous u₀)
    (hinit : ∀ x ∈ Set.Icc (0:ℝ) 1,
      |iter q u0 u1 u₀ 1 x - iter q u0 u1 u₀ 0 x| ≤ M)
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, CauchySeq (fun k => iter q u0 u1 u₀ k x)) :
    ContinuousOn (ulim q u0 u1 u₀ h) (Set.Icc (0:ℝ) 1) := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hden : 0 < 1 - 2 * L := by linarith
  have hr0 : 0 ≤ 2 * L := by linarith
  have hlim0 : Tendsto (fun n : ℕ => M * (2 * L) ^ n / (1 - 2 * L)) atTop (𝓝 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr
    have h2 := (h1.const_mul M).div_const (1 - 2 * L)
    simpa [mul_div_assoc] using h2
  rw [Metric.tendsto_atTop] at hlim0
  obtain ⟨N, hN⟩ := hlim0 (ε / 3) (by positivity)
  have hN' : M * (2 * L) ^ N / (1 - 2 * L) < ε / 3 := by
    have := hN N le_rfl
    rw [Real.dist_eq] at this
    rwa [sub_zero, abs_of_nonneg (by positivity)] at this
  have hcontN : ContinuousWithinAt (iter q u0 u1 u₀ N) (Set.Icc (0:ℝ) 1) x :=
    ((iter_continuous q hq u0 u1 u₀ hu₀ N).continuousOn).continuousWithinAt hx
  rw [Metric.continuousWithinAt_iff] at hcontN
  obtain ⟨δ, hδpos, hδ⟩ := hcontN (ε / 3) (by positivity)
  refine ⟨δ, hδpos, ?_⟩
  intro y hyI hxy
  have hb1 := ulim_uniform_bound q L M hL hr hq hLip hM u0 u1 u₀ hu₀ hinit h N y hyI
  have hb2 := ulim_uniform_bound q L M hL hr hq hLip hM u0 u1 u₀ hu₀ hinit h N x hx
  have hNx : |iter q u0 u1 u₀ N y - iter q u0 u1 u₀ N x| < ε / 3 := by
    have hh := hδ (x := y) hyI hxy
    simpa [Real.dist_eq] using hh
  have h1 : |ulim q u0 u1 u₀ h y - iter q u0 u1 u₀ N y| < ε / 3 := lt_of_le_of_lt hb1 hN'
  have h2 : |iter q u0 u1 u₀ N x - ulim q u0 u1 u₀ h x| < ε / 3 := by
    rw [abs_sub_comm]
    exact lt_of_le_of_lt hb2 hN'
  have h3 : |ulim q u0 u1 u₀ h y - iter q u0 u1 u₀ N y|
      + |iter q u0 u1 u₀ N y - iter q u0 u1 u₀ N x|
      + |iter q u0 u1 u₀ N x - ulim q u0 u1 u₀ h x| < ε := by linarith
  calc |ulim q u0 u1 u₀ h y - ulim q u0 u1 u₀ h x|
      = |(ulim q u0 u1 u₀ h y - iter q u0 u1 u₀ N y)
          + (iter q u0 u1 u₀ N y - iter q u0 u1 u₀ N x)
          + (iter q u0 u1 u₀ N x - ulim q u0 u1 u₀ h x)| := by ring_nf
    _ ≤ |ulim q u0 u1 u₀ h y - iter q u0 u1 u₀ N y|
          + |iter q u0 u1 u₀ N y - iter q u0 u1 u₀ N x|
          + |iter q u0 u1 u₀ N x - ulim q u0 u1 u₀ h x| := abs_add_three _ _ _
    _ < ε := h3
end DiplomP2lim
namespace DiplomP2loc
theorem bvpSol_lipschitz_on (q1 q2 : ℝ → ℝ)
    (hq1 : ContinuousOn q1 (Set.Icc (0:ℝ) 1))
    (hq2 : ContinuousOn q2 (Set.Icc (0:ℝ) 1))
    (u0 u1 C : ℝ) (hC : 0 ≤ C)
    (hq : ∀ x ∈ Set.Icc (0:ℝ) 1, |q1 x - q2 x| ≤ C) :
    ∀ x ∈ Set.Icc (0:ℝ) 1,
      |DiplomP2q.bvpSol q1 u0 u1 x - DiplomP2q.bvpSol q2 u0 u1 x| ≤ 2 * C := by
  intro x hx
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x ≤ 1 := hx.2
  have hu1 : Set.uIcc (0:ℝ) 1 = Set.Icc (0:ℝ) 1 := Set.uIcc_of_le (by norm_num)
  have hux : Set.uIcc (0:ℝ) x = Set.Icc (0:ℝ) x := Set.uIcc_of_le hx0
  have hq1u : ContinuousOn q1 (Set.uIcc (0:ℝ) 1) := hu1.symm ▸ hq1
  have hq2u : ContinuousOn q2 (Set.uIcc (0:ℝ) 1) := hu1.symm ▸ hq2
  have hsub : Set.uIcc (0:ℝ) x ⊆ Set.uIcc (0:ℝ) 1 := by
    rw [hux, hu1]
    exact fun s hs => ⟨hs.1, le_trans hs.2 hx1⟩
  have hq1x : ContinuousOn q1 (Set.uIcc (0:ℝ) x) := hq1u.mono hsub
  have hq2x : ContinuousOn q2 (Set.uIcc (0:ℝ) x) := hq2u.mono hsub
  let d : ℝ → ℝ := fun s => q1 s - q2 s
  have hdx : ContinuousOn d (Set.uIcc (0:ℝ) x) := hq1x.sub hq2x
  have hd1 : ContinuousOn d (Set.uIcc (0:ℝ) 1) := hq1u.sub hq2u

  have hI1 : IntervalIntegrable q1 volume 0 x := hq1x.intervalIntegrable (μ := volume)
  have hI2 : IntervalIntegrable q2 volume 0 x := hq2x.intervalIntegrable (μ := volume)
  have hI3 : IntervalIntegrable (fun s : ℝ => s * q1 s) volume 0 x :=
    ((continuous_id.continuousOn (s := Set.uIcc (0:ℝ) x)).mul hq1x).intervalIntegrable (μ := volume)
  have hI4 : IntervalIntegrable (fun s : ℝ => s * q2 s) volume 0 x :=
    ((continuous_id.continuousOn (s := Set.uIcc (0:ℝ) x)).mul hq2x).intervalIntegrable (μ := volume)
  have hI5 : IntervalIntegrable (fun s : ℝ => (1 - s) * q1 s) volume 0 1 :=
    (((continuous_const.sub continuous_id).continuousOn (s := Set.uIcc (0:ℝ) 1)).mul hq1u).intervalIntegrable (μ := volume)
  have hI6 : IntervalIntegrable (fun s : ℝ => (1 - s) * q2 s) volume 0 1 :=
    (((continuous_const.sub continuous_id).continuousOn (s := Set.uIcc (0:ℝ) 1)).mul hq2u).intervalIntegrable (μ := volume)
  have hA : (∫ s in 0..x, q1 s) - (∫ s in 0..x, q2 s) = ∫ s in 0..x, d s := by
    rw [← intervalIntegral.integral_sub hI1 hI2]
  have hB : (∫ s in 0..x, s * q1 s) - (∫ s in 0..x, s * q2 s)
      = ∫ s in 0..x, s * d s := by
    have h := intervalIntegral.integral_sub hI3 hI4
    convert h.symm using 1
    congr 1
    simp [d]
    ring
  have hCc : (∫ s in 0..1, (1 - s) * q1 s) - (∫ s in 0..1, (1 - s) * q2 s)
      = ∫ s in 0..1, (1 - s) * d s := by
    have h := intervalIntegral.integral_sub hI5 hI6
    convert h.symm using 1
    congr 1
    simp [d]
    ring
  have hdiff : DiplomP2q.bvpSol q1 u0 u1 x - DiplomP2q.bvpSol q2 u0 u1 x
      = x * (∫ s in 0..x, d s) - (∫ s in 0..x, s * d s)
        - x * (∫ s in 0..1, (1 - s) * d s) := by
    unfold DiplomP2q.bvpSol
    linear_combination x * hA - hB - x * hCc
  have hdC : ∀ s ∈ Set.uIcc (0:ℝ) x, |d s| ≤ C := by
    intro s hs
    have hs' : s ∈ Set.Icc (0:ℝ) x := hux ▸ hs
    have hs01 : s ∈ Set.Icc (0:ℝ) 1 := ⟨hs'.1, le_trans hs'.2 hx1⟩
    simpa [d] using hq s hs01
  have h1 : |x * (∫ s in 0..x, d s)| ≤ C := by
    have hI : |∫ s in 0..x, d s| ≤ C * x := by
      have h1' : |∫ s in 0..x, d s| ≤ ∫ s in 0..x, |d s| := by
        simpa [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := 0) (b := x)
            (f := d) hx0
      have h2' : (∫ s in 0..x, |d s|) ≤ ∫ s in 0..x, C := by
        apply intervalIntegral.integral_mono_on hx0
        · exact (hdx.abs).intervalIntegrable (μ := volume)
        · exact continuous_const.intervalIntegrable (μ := volume) 0 x
        · intro s hs; exact hdC s (hux.symm ▸ hs)
      have h3' : (∫ s in 0..x, C) = C * x := by simp [mul_comm]
      linarith
    rw [abs_mul, abs_of_nonneg hx0]
    have hle : x * |∫ s in 0..x, d s| ≤ x * (C * x) := mul_le_mul_of_nonneg_left hI hx0
    have hx2 : x * (C * x) ≤ C := by
      have hxx : x ^ 2 ≤ 1 := by nlinarith [hx0, hx1]
      nlinarith [hxx, hC]
    linarith
  have h2 : |∫ s in 0..x, s * d s| ≤ C / 2 := by
    have hI : |∫ s in 0..x, s * d s| ≤ ∫ s in 0..x, |s * d s| := by
      simpa [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := 0) (b := x)
          (f := fun s => s * d s) hx0
    have h2' : (∫ s in 0..x, |s * d s|) ≤ ∫ s in 0..x, (s * C) := by
      apply intervalIntegral.integral_mono_on hx0
      · exact ((continuous_id.continuousOn (s := Set.uIcc (0:ℝ) x)).mul hdx).abs.intervalIntegrable (μ := volume)
      · exact (continuous_id.mul continuous_const).intervalIntegrable (μ := volume) 0 x
      · intro s hs
        have hs' : s ∈ Set.Icc (0:ℝ) x := hux ▸ hs
        rw [abs_mul, abs_of_nonneg hs'.1]
        exact mul_le_mul_of_nonneg_left (hdC s (hux.symm ▸ hs)) hs'.1
    have h3' : (∫ s in 0..x, s * C) = C * x ^ 2 / 2 := by
      rw [intervalIntegral.integral_mul_const C (fun s : ℝ => s)]
      have hid : (∫ s in 0..x, s) = x ^ 2 / 2 := by simp
      rw [hid]
      ring
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx0, hx1]
    nlinarith [h3', hx2, hC]
  have h3 : |x * (∫ s in 0..1, (1 - s) * d s)| ≤ C / 2 := by
    have hI : |∫ s in 0..1, (1 - s) * d s| ≤ C / 2 := by
      have h1' : |∫ s in 0..1, (1 - s) * d s| ≤ ∫ s in 0..1, |(1 - s) * d s| := by
        simpa [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := 0) (b := 1)
            (f := fun s => (1 - s) * d s) (by norm_num)
      have h2' : (∫ s in 0..1, |(1 - s) * d s|) ≤ ∫ s in 0..1, ((1 - s) * C) := by
        apply intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
        · exact (((continuous_const.sub continuous_id).continuousOn (s := Set.uIcc (0:ℝ) 1)).mul hd1).abs.intervalIntegrable (μ := volume)
        · exact ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable (μ := volume) 0 1
        · intro s hs
          rw [abs_mul, abs_of_nonneg (by linarith [hs.1, hs.2])]
          exact mul_le_mul_of_nonneg_left (by
            have hs01 : s ∈ Set.Icc (0:ℝ) 1 := hs
            simpa [d] using hq s hs01) (by linarith [hs.2])
      have h3' : (∫ s in 0..1, ((1 - s) * C)) = C / 2 := by
        have hrw : ∀ s : ℝ, (1 - s) * C = C * (1 - s) := fun s => by ring
        simp_rw [hrw]
        rw [intervalIntegral.integral_const_mul]
        have h2e : (∫ s in 0..1, ((1:ℝ) - s)) = 1 / 2 := by
          rw [intervalIntegral.integral_sub (by simp) (by simp)]
          norm_num
        rw [h2e]
        ring
      linarith
    rw [abs_mul, abs_of_nonneg hx0]
    nlinarith [hI, hx0, hx1]
  rw [hdiff]
  have h4 : |x * (∫ s in 0..x, d s) - (∫ s in 0..x, s * d s)| ≤ C + C / 2 := by
    have hh : |x * (∫ s in 0..x, d s) - (∫ s in 0..x, s * d s)|
        ≤ |x * (∫ s in 0..x, d s)| + |∫ s in 0..x, s * d s| := by
      simpa using abs_sub_le (x * (∫ s in 0..x, d s)) 0 (∫ s in 0..x, s * d s)
    linarith [h1, h2]
  have h5 : |(x * (∫ s in 0..x, d s) - (∫ s in 0..x, s * d s))
      - x * (∫ s in 0..1, (1 - s) * d s)|
      ≤ |x * (∫ s in 0..x, d s) - (∫ s in 0..x, s * d s)|
        + |x * (∫ s in 0..1, (1 - s) * d s)| := by
    simpa using abs_sub_le (x * (∫ s in 0..x, d s) - (∫ s in 0..x, s * d s)) 0
      (x * (∫ s in 0..1, (1 - s) * d s))
  linarith [h4, h3, h5]
theorem ulim_fixed (q : ℝ → ℝ) (L M : ℝ) (hL : 0 ≤ L) (hr : 2 * L < 1)
    (hq : Continuous q) (hLip : ∀ a b, |q a - q b| ≤ L * |a - b|) (hM : 0 ≤ M)
    (u0 u1 : ℝ) (u₀ : ℝ → ℝ) (hu₀ : Continuous u₀)
    (hinit : ∀ x ∈ Set.Icc (0:ℝ) 1,
      |DiplomP2iter.iter q u0 u1 u₀ 1 x - DiplomP2iter.iter q u0 u1 u₀ 0 x| ≤ M)
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, CauchySeq (fun k => DiplomP2iter.iter q u0 u1 u₀ k x))
    (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    DiplomP2lim.ulim q u0 u1 u₀ h x
      = DiplomP2q.bvpSol (DiplomP2iter.src q (DiplomP2lim.ulim q u0 u1 u₀ h)) u0 u1 x := by
  have hden : 0 < 1 - 2 * L := by linarith
  have hr0 : 0 ≤ 2 * L := by linarith

  have h1 : Tendsto (fun k => DiplomP2q.bvpSol
      (DiplomP2iter.src q (DiplomP2iter.iter q u0 u1 u₀ k)) u0 u1 x)
      atTop (𝓝 (DiplomP2lim.ulim q u0 u1 u₀ h x)) := by
    have ht := (DiplomP2lim.ulim_tendsto q u0 u1 u₀ h x hx).comp (tendsto_add_atTop_nat 1)
    convert ht using 1
    · ext k
      simp [DiplomP2iter.iter, DiplomP2iter.Tbvp]

  have hbound : ∀ k, |DiplomP2q.bvpSol (DiplomP2iter.src q (DiplomP2iter.iter q u0 u1 u₀ k)) u0 u1 x
      - DiplomP2q.bvpSol (DiplomP2iter.src q (DiplomP2lim.ulim q u0 u1 u₀ h)) u0 u1 x|
      ≤ 2 * (L * (M * (2 * L) ^ k / (1 - 2 * L))) := by
    intro k
    apply bvpSol_lipschitz_on
      (DiplomP2iter.src q (DiplomP2iter.iter q u0 u1 u₀ k))
      (DiplomP2iter.src q (DiplomP2lim.ulim q u0 u1 u₀ h))
    · exact (hq.comp (DiplomP2iter.iter_continuous q hq u0 u1 u₀ hu₀ k)).continuousOn
    · exact hq.comp_continuousOn
        (DiplomP2lim.ulim_continuousOn q L M hL hr hq hLip hM u0 u1 u₀ hu₀ hinit h)
    · positivity
    · intro y hy
      show |q (DiplomP2iter.iter q u0 u1 u₀ k y) - q (DiplomP2lim.ulim q u0 u1 u₀ h y)|
        ≤ L * (M * (2 * L) ^ k / (1 - 2 * L))
      have h1' : |DiplomP2iter.iter q u0 u1 u₀ k y - DiplomP2lim.ulim q u0 u1 u₀ h y|
          ≤ M * (2 * L) ^ k / (1 - 2 * L) := by
        rw [abs_sub_comm]
        exact DiplomP2lim.ulim_uniform_bound q L M hL hr hq hLip hM u0 u1 u₀ hu₀ hinit h k y hy
      calc |q (DiplomP2iter.iter q u0 u1 u₀ k y) - q (DiplomP2lim.ulim q u0 u1 u₀ h y)|
          ≤ L * |DiplomP2iter.iter q u0 u1 u₀ k y - DiplomP2lim.ulim q u0 u1 u₀ h y| := hLip _ _
        _ ≤ L * (M * (2 * L) ^ k / (1 - 2 * L)) := mul_le_mul_of_nonneg_left h1' hL
    · exact hx
  have hlimk : Tendsto (fun k => 2 * (L * (M * (2 * L) ^ k / (1 - 2 * L)))) atTop (𝓝 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr
    have h2' : Tendsto (fun k : ℕ => M * (2 * L) ^ k / (1 - 2 * L)) atTop (𝓝 0) := by
      have h := (hp.const_mul M).div_const (1 - 2 * L)
      simpa [mul_div_assoc] using h
    have h3' : Tendsto (fun k : ℕ => L * (M * (2 * L) ^ k / (1 - 2 * L))) atTop (𝓝 (L * 0)) :=
      h2'.const_mul L
    have h4' : Tendsto (fun k : ℕ => 2 * (L * (M * (2 * L) ^ k / (1 - 2 * L)))) atTop (𝓝 (2 * 0)) := by
      simpa using h3'.const_mul 2
    simpa using h4'
  have hzero : Tendsto (fun k => DiplomP2q.bvpSol
      (DiplomP2iter.src q (DiplomP2iter.iter q u0 u1 u₀ k)) u0 u1 x
      - DiplomP2q.bvpSol (DiplomP2iter.src q (DiplomP2lim.ulim q u0 u1 u₀ h)) u0 u1 x)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero (fun k => abs_nonneg _) hbound hlimk
  have h2 : Tendsto (fun k => DiplomP2q.bvpSol
      (DiplomP2iter.src q (DiplomP2iter.iter q u0 u1 u₀ k)) u0 u1 x) atTop
      (𝓝 (DiplomP2q.bvpSol (DiplomP2iter.src q (DiplomP2lim.ulim q u0 u1 u₀ h)) u0 u1 x)) :=
    tendsto_sub_nhds_zero_iff.mp hzero
  exact tendsto_nhds_unique h1 h2
theorem ulim_zero (q : ℝ → ℝ) (L M : ℝ) (hL : 0 ≤ L) (hr : 2 * L < 1)
    (hq : Continuous q) (hLip : ∀ a b, |q a - q b| ≤ L * |a - b|) (hM : 0 ≤ M)
    (u0 u1 : ℝ) (u₀ : ℝ → ℝ) (hu₀ : Continuous u₀)
    (hinit : ∀ x ∈ Set.Icc (0:ℝ) 1,
      |DiplomP2iter.iter q u0 u1 u₀ 1 x - DiplomP2iter.iter q u0 u1 u₀ 0 x| ≤ M)
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, CauchySeq (fun k => DiplomP2iter.iter q u0 u1 u₀ k x)) :
    DiplomP2lim.ulim q u0 u1 u₀ h 0 = u0 := by
  have hfix := ulim_fixed q L M hL hr hq hLip hM u0 u1 u₀ hu₀ hinit h 0 (by norm_num)
  rw [hfix]
  exact DiplomP2q.bvpSol_zero _ _ _
end DiplomP2loc
namespace DiplomP2sec
theorem ulim_one (q : ℝ → ℝ) (L M : ℝ) (hL : 0 ≤ L) (hr : 2 * L < 1)
    (hq : Continuous q) (hLip : ∀ a b, |q a - q b| ≤ L * |a - b|) (hM : 0 ≤ M)
    (u0 u1 : ℝ) (u₀ : ℝ → ℝ) (hu₀ : Continuous u₀)
    (hinit : ∀ x ∈ Set.Icc (0:ℝ) 1,
      |DiplomP2iter.iter q u0 u1 u₀ 1 x - DiplomP2iter.iter q u0 u1 u₀ 0 x| ≤ M)
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, CauchySeq (fun k => DiplomP2iter.iter q u0 u1 u₀ k x)) :
    DiplomP2lim.ulim q u0 u1 u₀ h 1 = u1 := by
  have hfix := DiplomP2loc.ulim_fixed q L M hL hr hq hLip hM u0 u1 u₀ hu₀ hinit h 1
    (by norm_num)
  rw [hfix]
  exact bvpSol_one_on (DiplomP2iter.src q (DiplomP2lim.ulim q u0 u1 u₀ h))
    (hq.comp_continuousOn
      (DiplomP2lim.ulim_continuousOn q L M hL hr hq hLip hM u0 u1 u₀ hu₀ hinit h)) u0 u1
theorem ulim_second (q : ℝ → ℝ) (L M : ℝ) (hL : 0 ≤ L) (hr : 2 * L < 1)
    (hq : Continuous q) (hLip : ∀ a b, |q a - q b| ≤ L * |a - b|) (hM : 0 ≤ M)
    (u0 u1 : ℝ) (u₀ : ℝ → ℝ) (hu₀ : Continuous u₀)
    (hinit : ∀ x ∈ Set.Icc (0:ℝ) 1,
      |DiplomP2iter.iter q u0 u1 u₀ 1 x - DiplomP2iter.iter q u0 u1 u₀ 0 x| ≤ M)
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, CauchySeq (fun k => DiplomP2iter.iter q u0 u1 u₀ k x))
    (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (deriv (DiplomP2lim.ulim q u0 u1 u₀ h))
      (q (DiplomP2lim.ulim q u0 u1 u₀ h x)) x := by
  have hU : ContinuousOn (DiplomP2lim.ulim q u0 u1 u₀ h) (Set.Icc (0:ℝ) 1) :=
    DiplomP2lim.ulim_continuousOn q L M hL hr hq hLip hM u0 u1 u₀ hu₀ hinit h
  have hsrc : ContinuousOn (DiplomP2iter.src q (DiplomP2lim.ulim q u0 u1 u₀ h))
      (Set.Icc (0:ℝ) 1) := hq.comp_continuousOn hU
  have heq : (fun y => DiplomP2lim.ulim q u0 u1 u₀ h y)
      =ᶠ[𝓝 x] (fun y => DiplomP2q.bvpSol
        (DiplomP2iter.src q (DiplomP2lim.ulim q u0 u1 u₀ h)) u0 u1 y) := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
    exact DiplomP2loc.ulim_fixed q L M hL hr hq hLip hM u0 u1 u₀ hu₀ hinit h y hy
  have h2 : HasDerivAt (deriv (DiplomP2q.bvpSol
      (DiplomP2iter.src q (DiplomP2lim.ulim q u0 u1 u₀ h)) u0 u1))
      (DiplomP2iter.src q (DiplomP2lim.ulim q u0 u1 u₀ h) x) x :=
    bvpSol_second_on _ hsrc u0 u1 x hx
  have hderiv : (fun y => deriv (DiplomP2lim.ulim q u0 u1 u₀ h) y)
      =ᶠ[𝓝 x] (fun y => deriv (DiplomP2q.bvpSol
        (DiplomP2iter.src q (DiplomP2lim.ulim q u0 u1 u₀ h)) u0 u1) y) := heq.deriv
  exact h2.congr_of_eventuallyEq hderiv
end DiplomP2sec
namespace DiplomP2sub
theorem affine_nagumo (a b f0 f1 c L : ℝ) (hb : 0 < b) (hL : 0 ≤ L)
    (habs : |f1| ≤ L) (hc : L ≤ c) (hB : b * (c - f1) < 1) :
    ∃ v, (a - b * f0) / (1 - b * (c - f1)) - 1 ≤ v ∧
      v ≤ (a - b * f0) / (1 - b * (c - f1)) + 1 ∧
      a - b * (f0 + f1 * v - c * v) = v := by
  set A : ℝ := a - b * f0 with hA
  set B : ℝ := b * (c - f1) with hBdef
  set vs : ℝ := A / (1 - B) with hvs
  have hden : 0 < 1 - B := by rw [hBdef]; linarith
  have hdenne : 1 - B ≠ 0 := ne_of_gt hden

  have hS : ∀ v : ℝ, a - b * (f0 + f1 * v - c * v) = A + B * v := by
    intro v; rw [hA, hBdef]; ring

  have hfix : A + B * vs = vs := by
    rw [hvs]; field_simp; ring

  have hα : vs - 1 ≤ a - b * (f0 + f1 * (vs - 1) - c * (vs - 1)) := by
    rw [hS]
    have : A + B * (vs - 1) - (vs - 1) = 1 - B := by
      have h1 : A + B * vs - vs = 0 := by linarith [hfix]
      linarith [h1]
    linarith
  have hβ : a - b * (f0 + f1 * (vs + 1) - c * (vs + 1)) ≤ vs + 1 := by
    rw [hS]
    have : A + B * (vs + 1) - (vs + 1) = B - 1 := by
      have h1 : A + B * vs - vs = 0 := by linarith [hfix]
      linarith [h1]
    linarith

  have hLip : ∀ x y : ℝ, |(f0 + f1 * x) - (f0 + f1 * y)| ≤ L * |x - y| := by
    intro x y
    have h1 : (f0 + f1 * x) - (f0 + f1 * y) = f1 * (x - y) := by ring
    rw [h1, abs_mul]
    exact mul_le_mul_of_nonneg_right habs (abs_nonneg _)
  have hTanti : Antitone (fun w : ℝ => a - b * w) := by
    intro x y hxy
    show a - b * y ≤ a - b * x
    nlinarith
  have hTcont : Continuous (fun w : ℝ => a - b * w) := by fun_prop
  obtain ⟨v, h1, h2, h3⟩ := DiplomP2nag.nagumo_concrete (fun v => f0 + f1 * v) L c hL
    hLip hc (fun w => a - b * w) hTanti hTcont (vs - 1) (vs + 1)
    (by linarith) hα hβ
  refine ⟨v, ?_, ?_, h3⟩
  · rw [hvs] at h1 ⊢
    exact h1
  · rw [hvs] at h2 ⊢
    exact h2
theorem nagumo_end_to_end (q : ℝ → ℝ) (L M : ℝ) (hL : 0 ≤ L) (hr : 2 * L < 1)
    (hq : Continuous q) (hLip : ∀ a b, |q a - q b| ≤ L * |a - b|) (hM : 0 ≤ M)
    (u0 u1 : ℝ) (u₀ : ℝ → ℝ) (hu₀ : Continuous u₀)
    (hinit : ∀ x ∈ Set.Icc (0:ℝ) 1,
      |DiplomP2iter.iter q u0 u1 u₀ 1 x - DiplomP2iter.iter q u0 u1 u₀ 0 x| ≤ M) :
    ∃ u : ℝ → ℝ, u 0 = u0 ∧ u 1 = u1 ∧
      ContinuousOn u (Set.Icc (0:ℝ) 1) ∧
      (∀ x ∈ Set.Ioo (0:ℝ) 1, HasDerivAt (deriv u) (q (u x)) x) := by
  have h : ∀ x ∈ Set.Icc (0:ℝ) 1,
      CauchySeq (fun k => DiplomP2iter.iter q u0 u1 u₀ k x) :=
    DiplomP2iter.iter_cauchy q L M hL hr hq hLip hM u0 u1 u₀ hu₀ hinit
  refine ⟨DiplomP2lim.ulim q u0 u1 u₀ h,
    DiplomP2loc.ulim_zero q L M hL hr hq hLip hM u0 u1 u₀ hu₀ hinit h,
    DiplomP2sec.ulim_one q L M hL hr hq hLip hM u0 u1 u₀ hu₀ hinit h,
    DiplomP2lim.ulim_continuousOn q L M hL hr hq hLip hM u0 u1 u₀ hu₀ hinit h, ?_⟩
  intro x hx
  exact DiplomP2sec.ulim_second q L M hL hr hq hLip hM u0 u1 u₀ hu₀ hinit h x hx
end DiplomP2sub
namespace DiplomP2mono
theorem affine_monotone_nagumo (f : ℝ → ℝ) (L c vstar : ℝ) (hL : 0 ≤ L) (hc : L ≤ c)
    (hLip : ∀ a b, |f a - f b| ≤ L * |a - b|)
    (hroot : f vstar - c * vstar = 0) (hsize : L + c ≤ 8) :
    ∃ u : ℝ → ℝ, u 0 = vstar ∧ u 1 = vstar ∧
      ContinuousOn u (Set.Icc (0:ℝ) 1) ∧
      (∀ x ∈ Set.Ioo (0:ℝ) 1, HasDerivAt (deriv u) (f (u x) - c * u x) x) := by
  let q : ℝ → ℝ := fun v => f v - c * v
  have hqcont : Continuous q := DiplomP2nag.q_continuous f L c hL hLip
  have hqanti : Antitone q := DiplomP2nag.q_antitone f L c hLip hc
  have hM0 : 0 ≤ L + c := by linarith
  have hc0 : 0 ≤ c := le_trans hL hc

  have hqbound : ∀ z ∈ Set.Icc (vstar - 1) (vstar + 1), |q z| ≤ L + c := by
    intro z hz
    have hzdist : |z - vstar| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hz.1, hz.2]
    have hdiff : q z = (f z - f vstar) - c * (z - vstar) := by
      simp only [q]
      have h : f z - c * z = (f z - f vstar) - c * (z - vstar) + (f vstar - c * vstar) := by
        ring
      rw [h, hroot]
      ring
    rw [hdiff]
    have h1 : |(f z - f vstar) - c * (z - vstar)|
        ≤ |f z - f vstar| + |c * (z - vstar)| := by
      rw [sub_eq_add_neg]
      calc |(f z - f vstar) + -(c * (z - vstar))|
          ≤ |f z - f vstar| + |-(c * (z - vstar))| := abs_add_le _ _
        _ = |f z - f vstar| + |c * (z - vstar)| := by rw [abs_neg]
    have h2 : |f z - f vstar| ≤ L * |z - vstar| := hLip z vstar
    have h3 : |c * (z - vstar)| = c * |z - vstar| := by
      rw [abs_mul, abs_of_nonneg hc0]
    have h5 : (L + c) * |z - vstar| ≤ (L + c) * 1 :=
      mul_le_mul_of_nonneg_left hzdist hM0
    nlinarith [h1, h2, h3, h5]

  have hqα : q (vstar - 1) ≤ 8 := by
    have h := hqbound (vstar - 1) ⟨by linarith, by linarith⟩
    linarith [(abs_le.mp h).2, hsize]
  have hqβ : -8 ≤ q (vstar + 1) := by
    have h := hqbound (vstar + 1) ⟨by linarith, by linarith⟩
    linarith [(abs_le.mp h).1, hsize]

  have hsub : ∀ x ∈ Set.Icc (0:ℝ) 1,
      (fun _ : ℝ => vstar - 1) x
        ≤ DiplomP2iter.Tbvp q vstar vstar (fun _ : ℝ => vstar - 1) x := by
    intro x hx
    have hformula : DiplomP2iter.Tbvp q vstar vstar (fun _ : ℝ => vstar - 1) x
        = vstar + q (vstar - 1) * (x * x - x) / 2 := by
      show DiplomP2q.bvpSol (DiplomP2iter.src q (fun _ : ℝ => vstar - 1))
        vstar vstar x = _
      have hsrc : DiplomP2iter.src q (fun _ : ℝ => vstar - 1)
          = fun _ => q (vstar - 1) := rfl
      rw [hsrc, bvpSol_const]
      ring
    rw [hformula]
    have hxnn : 0 ≤ x * (1 - x) := by nlinarith [hx.1, hx.2]
    have hxle : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
    have hprod : q (vstar - 1) * (x * (1 - x)) ≤ 2 := by
      by_cases hqn : q (vstar - 1) ≤ 0
      · have h0 : q (vstar - 1) * (x * (1 - x)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hqn hxnn
        linarith
      · push Not at hqn
        have h8 : (0:ℝ) ≤ 8 := by norm_num
        have := mul_le_mul hqα hxle hxnn h8
        nlinarith
    have heq : q (vstar - 1) * (x * x - x) / 2
        = -(q (vstar - 1) * (x * (1 - x))) / 2 := by ring
    rw [heq]
    linarith

  have hsup : ∀ x ∈ Set.Icc (0:ℝ) 1,
      DiplomP2iter.Tbvp q vstar vstar (fun _ : ℝ => vstar + 1) x
        ≤ (fun _ : ℝ => vstar + 1) x := by
    intro x hx
    have hformula : DiplomP2iter.Tbvp q vstar vstar (fun _ : ℝ => vstar + 1) x
        = vstar + q (vstar + 1) * (x * x - x) / 2 := by
      show DiplomP2q.bvpSol (DiplomP2iter.src q (fun _ : ℝ => vstar + 1))
        vstar vstar x = _
      have hsrc : DiplomP2iter.src q (fun _ : ℝ => vstar + 1)
          = fun _ => q (vstar + 1) := rfl
      rw [hsrc, bvpSol_const]
      ring
    rw [hformula]
    have hxnn : 0 ≤ x * (1 - x) := by nlinarith [hx.1, hx.2]
    have hxle : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
    have hprod : -2 ≤ q (vstar + 1) * (x * (1 - x)) := by
      by_cases hqp : 0 ≤ q (vstar + 1)
      · have h0 : 0 ≤ q (vstar + 1) * (x * (1 - x)) := mul_nonneg hqp hxnn
        linarith
      · push Not at hqp
        have h1 : q (vstar + 1) * (1 / 4) ≤ q (vstar + 1) * (x * (1 - x)) :=
          mul_le_mul_of_nonpos_left hxle hqp.le
        have h2 : (-8:ℝ) * (1 / 4) ≤ q (vstar + 1) * (1 / 4) :=
          mul_le_mul_of_nonneg_right hqβ (by norm_num)
        linarith
    have heq : q (vstar + 1) * (x * x - x) / 2
        = -(q (vstar + 1) * (x * (1 - x))) / 2 := by ring
    rw [heq]
    linarith
  have hend := nagumo_monotone_end_to_end q hqcont hqanti vstar vstar
    (vstar - 1) (vstar + 1) (L + c) (by linarith) hqbound hsub hsup
  simpa only [q] using hend
theorem affine_monotone_nagumo_example :
    ∃ u : ℝ → ℝ, u 0 = 0 ∧ u 1 = 0 ∧
      ContinuousOn u (Set.Icc (0:ℝ) 1) ∧
      (∀ x ∈ Set.Ioo (0:ℝ) 1, HasDerivAt (deriv u) (-(u x)) x) := by
  have hLip : ∀ a b : ℝ, |(0:ℝ) - 0| ≤ 0 * |a - b| := by
    intro a b
    simp
  simpa using affine_monotone_nagumo (fun _ => 0) 0 1 0 (by norm_num) (by norm_num)
    hLip (by norm_num) (by norm_num)
end DiplomP2mono

namespace DiplomP2examples
theorem bvpSol_affine_src (c0 c1 u0 u1 x : ℝ) :
    DiplomP2q.bvpSol (fun s => c0 + c1 * s) u0 u1 x
      = u0 + (u1 - u0) * x + c0 * (x * x - x) / 2 + c1 * (x * x * x - x) / 6 := by
  unfold DiplomP2q.bvpSol
  have h1 : (∫ s in (0:ℝ)..x, (c0 + c1 * s)) = c0 * x + c1 * x ^ 2 / 2 := by
    rw [intervalIntegral.integral_add (f := fun _ : ℝ => c0) (g := fun s : ℝ => c1 * s)
      intervalIntegrable_const
      ((continuous_const.mul continuous_id).intervalIntegrable (μ := volume) 0 x)]
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    ring
  have h2 : (∫ s in (0:ℝ)..x, s * (c0 + c1 * s)) = c0 * x ^ 2 / 2 + c1 * x ^ 3 / 3 := by
    have hcongr : (∫ s in (0:ℝ)..x, s * (c0 + c1 * s))
        = ∫ s in (0:ℝ)..x, (c0 * s + c1 * (s * s)) := by
      apply intervalIntegral.integral_congr
      intro s _
      ring
    rw [hcongr]
    rw [intervalIntegral.integral_add (f := fun s : ℝ => c0 * s)
      (g := fun s : ℝ => c1 * (s * s))
      ((continuous_const.mul continuous_id).intervalIntegrable (μ := volume) 0 x)
      ((continuous_const.mul (continuous_id.mul continuous_id)).intervalIntegrable
        (μ := volume) 0 x)]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id]
    have hsq : (∫ s in (0:ℝ)..x, s * s) = x ^ 3 / 3 := by
      rw [show (fun s : ℝ => s * s) = (fun s : ℝ => s ^ 2) by funext s; ring]
      rw [integral_pow]
      norm_num
    rw [hsq]
    ring
  have h3 : (∫ s in (0:ℝ)..1, (1 - s) * (c0 + c1 * s)) = c0 / 2 + c1 / 6 := by
    have hcongr : (∫ s in (0:ℝ)..1, (1 - s) * (c0 + c1 * s))
        = ∫ s in (0:ℝ)..1, (c0 + (c1 - c0) * s - c1 * (s * s)) := by
      apply intervalIntegral.integral_congr
      intro s _
      ring
    rw [hcongr]
    rw [intervalIntegral.integral_sub (f := fun s : ℝ => c0 + (c1 - c0) * s)
      (g := fun s : ℝ => c1 * (s * s))
      ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable
        (μ := volume) 0 1)
      ((continuous_const.mul (continuous_id.mul continuous_id)).intervalIntegrable
        (μ := volume) 0 1)]
    have hlin : (∫ s in (0:ℝ)..1, (c0 + (c1 - c0) * s)) = c0 + (c1 - c0) / 2 := by
      rw [intervalIntegral.integral_add (f := fun _ : ℝ => c0)
        (g := fun s : ℝ => (c1 - c0) * s)
        intervalIntegrable_const
        ((continuous_const.mul continuous_id).intervalIntegrable (μ := volume) 0 1)]
      rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
      ring
    have hsq : (∫ s in (0:ℝ)..1, s * s) = 1 / 3 := by
      rw [show (fun s : ℝ => s * s) = (fun s : ℝ => s ^ 2) by funext s; ring]
      rw [integral_pow]
      norm_num
    rw [hlin, intervalIntegral.integral_const_mul, hsq]
    ring
  rw [h1, h2, h3]
  ring
theorem nonconstant_barrier_example :
    ∃ u : ℝ → ℝ, u 0 = 0 ∧ u 1 = 0 ∧
      ContinuousOn u (Set.Icc (0:ℝ) 1) ∧
      (∀ x ∈ Set.Ioo (0:ℝ) 1, HasDerivAt (deriv u) (-(u x)) x) := by

  have hq : Continuous (fun v : ℝ => -v) := by fun_prop
  have hanti : Antitone (fun v : ℝ => -v) := by
    intro a b hab
    show -b ≤ -a
    linarith
  have hα : Continuous (fun x : ℝ => -1 - x) := by fun_prop
  have hβ : Continuous (fun x : ℝ => 1 + x) := by fun_prop

  have hTa : ∀ x : ℝ, DiplomP2iter.Tbvp (fun v : ℝ => -v) 0 0 (fun x => -1 - x) x
      = (x * x - x) / 2 + (x * x * x - x) / 6 := by
    intro x
    show DiplomP2q.bvpSol (DiplomP2iter.src (fun v : ℝ => -v) (fun x => -1 - x)) 0 0 x = _
    have hsrc : DiplomP2iter.src (fun v : ℝ => -v) (fun x => -1 - x)
        = fun s => 1 + 1 * s := by
      funext s
      simp only [DiplomP2iter.src]
      ring
    rw [hsrc, bvpSol_affine_src]
    ring
  have hTb : ∀ x : ℝ, DiplomP2iter.Tbvp (fun v : ℝ => -v) 0 0 (fun x => 1 + x) x
      = -(x * x - x) / 2 - (x * x * x - x) / 6 := by
    intro x
    show DiplomP2q.bvpSol (DiplomP2iter.src (fun v : ℝ => -v) (fun x => 1 + x)) 0 0 x = _
    have hsrc : DiplomP2iter.src (fun v : ℝ => -v) (fun x => 1 + x)
        = fun s => -1 + (-1) * s := by
      funext s
      simp only [DiplomP2iter.src]
      ring
    rw [hsrc, bvpSol_affine_src]
    ring
  have hsub : ∀ x ∈ Set.Icc (0:ℝ) 1,
      (fun x : ℝ => -1 - x) x
        ≤ DiplomP2iter.Tbvp (fun v : ℝ => -v) 0 0 (fun x => -1 - x) x := by
    intro x hx
    rw [hTa x]
    nlinarith [hx.1, hx.2, sq_nonneg x, mul_nonneg hx.1 (sq_nonneg x)]
  have hsup : ∀ x ∈ Set.Icc (0:ℝ) 1,
      DiplomP2iter.Tbvp (fun v : ℝ => -v) 0 0 (fun x => 1 + x) x
        ≤ (fun x : ℝ => 1 + x) x := by
    intro x hx
    rw [hTb x]
    nlinarith [hx.1, hx.2, sq_nonneg x, mul_nonneg hx.1 (sq_nonneg x)]
  have hMb : ∀ z ∈ Set.Icc (-2:ℝ) 2, |(fun v : ℝ => -v) z| ≤ 2 := by
    intro z hz
    show |(-z:ℝ)| ≤ 2
    rw [abs_neg, abs_le]
    exact ⟨hz.1, hz.2⟩
  have hend := DiplomP2monoFun.nagumo_monotone_end_to_end_fun (fun v : ℝ => -v) hq hanti
    0 0 (-2) 2 2 (fun x : ℝ => -1 - x) (fun x : ℝ => 1 + x) hα hβ (by norm_num)
    (fun y hy => by linarith [hy.2])
    (fun y hy => by linarith [hy.2])
    hMb hsub hsup
    (fun x hx => by linarith [hx.1])
  simpa using hend
end DiplomP2examples
namespace DiplomResidual
open Set Filter
def IsResidualApprox (f : ℝ → ℝ → ℝ → ℝ) (U : ℝ → ℝ → ℝ) (k : ℕ) : Prop :=
  ∃ C, 0 < C ∧ ∀ ε > 0, ∀ x ∈ Set.Icc (0 : ℝ) 1,
    |ε * deriv (fun y => U y ε) x - f (U x ε) x ε| ≤ C * ε ^ k
def IsAsymptoticApprox (u U : ℝ → ℝ → ℝ) (k : ℕ) : Prop :=
  ∃ C, 0 < C ∧ ∀ ε > 0, ∀ x ∈ Set.Icc (0 : ℝ) 1,
    |u x ε - U x ε| ≤ C * ε ^ k
theorem asymptotic_of_eq (u U : ℝ → ℝ → ℝ) (k : ℕ)
    (h : ∀ x ε, u x ε = U x ε) : IsAsymptoticApprox u U k := by
  refine ⟨1, one_pos, fun ε hε x hx => ?_⟩
  rw [h x ε, sub_self, abs_zero]
  positivity
end DiplomResidual
namespace DiplomOneSided
open Set Filter
theorem HasLeftDerivAt.of_hasDerivAt {f : ℝ → ℝ} {f' t : ℝ}
    (h : HasDerivAt f f' t) : HasLeftDerivAt f f' t :=
  h.hasDerivWithinAt
theorem HasRightDerivAt.of_hasDerivAt {f : ℝ → ℝ} {f' t : ℝ}
    (h : HasDerivAt f f' t) : HasRightDerivAt f f' t :=
  h.hasDerivWithinAt
theorem leftDeriv_nonneg_of_localMax {f : ℝ → ℝ} {f' t : ℝ}
    (hmax : ∀ᶠ x in 𝓝[Set.Iio t] t, f x ≤ f t)
    (hd : HasLeftDerivAt f f' t) : 0 ≤ f' := by
  unfold HasLeftDerivAt at hd
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp : t ∉ Set.Iio t)] at hd
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hd ?_
  filter_upwards [hmax, self_mem_nhdsWithin] with x hx hxs
  have hnum : f x - f t ≤ 0 := sub_nonpos.mpr hx
  have hden : x - t < 0 := sub_neg.mpr hxs
  show (0 : ℝ) ≤ slope f t x
  rw [slope_def_field]
  have h1 : 0 ≤ f t - f x := by linarith
  have h2 : 0 ≤ t - x := by linarith
  have heq : (f x - f t) / (x - t) = (f t - f x) / (t - x) := by
    rw [show f x - f t = -(f t - f x) by ring,
        show x - t = -(t - x) by ring, neg_div_neg_eq]
  rw [heq]
  exact div_nonneg h1 h2
theorem rightDeriv_nonpos_of_localMax {f : ℝ → ℝ} {f' t : ℝ}
    (hmax : ∀ᶠ x in 𝓝[Set.Ioi t] t, f x ≤ f t)
    (hd : HasRightDerivAt f f' t) : f' ≤ 0 := by
  unfold HasRightDerivAt at hd
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp : t ∉ Set.Ioi t)] at hd
  refine le_of_tendsto_of_tendsto hd tendsto_const_nhds ?_
  filter_upwards [hmax, self_mem_nhdsWithin] with x hx hxs
  have hnum : f x - f t ≤ 0 := sub_nonpos.mpr hx
  have hden : 0 < x - t := sub_pos.mpr hxs
  show slope f t x ≤ 0
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg hnum hden.le
theorem cornerMax_derivs_zero {f : ℝ → ℝ} {fL fR t : ℝ}
    (hmaxL : ∀ᶠ x in 𝓝[Set.Iio t] t, f x ≤ f t)
    (hmaxR : ∀ᶠ x in 𝓝[Set.Ioi t] t, f x ≤ f t)
    (hL : HasLeftDerivAt f fL t) (hR : HasRightDerivAt f fR t)
    (hjump : fL ≤ fR) : fL = 0 ∧ fR = 0 := by
  have h1 : 0 ≤ fL := leftDeriv_nonneg_of_localMax hmaxL hL
  have h2 : fR ≤ 0 := rightDeriv_nonpos_of_localMax hmaxR hR
  constructor <;> linarith
theorem example_leftDeriv : HasLeftDerivAt (fun x : ℝ => -x) (-1) 0 :=
  (hasDerivAt_id (0 : ℝ)).neg.hasDerivWithinAt
theorem example_rightDeriv : HasRightDerivAt (fun x : ℝ => x) 1 0 :=
  (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt
theorem example_jump_direction : ¬ ((1 : ℝ) ≤ -1) := by norm_num
end DiplomOneSided
namespace DiplomJump
open Set Filter
theorem rightCorner_contradiction
    (w wR wR2 : ℝ → ℝ) (t₀ b : ℝ) (htb : t₀ < b)
    (hcont : ContinuousOn w (Set.Icc t₀ b))
    (hcontR : ContinuousOn wR (Set.Icc t₀ b))
    (hd : ∀ x ∈ Set.Ioo t₀ b, HasDerivAt w (wR x) x)
    (hd2 : ∀ x ∈ Set.Ioo t₀ b, HasDerivAt wR (wR2 x) x)
    (hneg : ∀ x ∈ Set.Ioo t₀ b, wR2 x < 0)
    (hmin : ∀ x ∈ Set.Icc t₀ b, w t₀ ≤ w x)
    (hwRt : wR t₀ = 0) : False := by
  set c₂ := (t₀ + b) / 2 with hc₂def
  have ht₀c₂ : t₀ < c₂ := by simp [hc₂def]; linarith
  have hc₂b : c₂ < b := by simp [hc₂def]; linarith
  have hcontw₂ : ContinuousOn w (Set.Icc t₀ c₂) :=
    hcont.mono (Set.Icc_subset_Icc le_rfl hc₂b.le)

  obtain ⟨d, hd_mem, hd_val⟩ := exists_hasDerivAt_eq_slope w wR ht₀c₂ hcontw₂
    (fun x hx => hd x ⟨hx.1, by linarith [hx.2, hc₂b]⟩)
  have hd_pos : t₀ < d := hd_mem.1
  have hd_c₂ : d < c₂ := hd_mem.2

  have hcontR₃ : ContinuousOn wR (Set.Icc t₀ d) :=
    hcontR.mono (Set.Icc_subset_Icc le_rfl (by linarith [hd_c₂, hc₂b]))
  obtain ⟨e, he_mem, he_val⟩ := exists_hasDerivAt_eq_slope wR wR2 hd_pos hcontR₃
    (fun x hx => hd2 x ⟨hx.1, by linarith [hx.2, hd_c₂, hc₂b]⟩)
  have he_neg : wR2 e < 0 := hneg e ⟨he_mem.1, by linarith [he_mem.2, hd_c₂, hc₂b]⟩
  have hden : 0 < d - t₀ := by linarith
  have hwRd : wR d < 0 := by
    have hdiv : (wR d - wR t₀) / (d - t₀) < 0 := by
      rw [← he_val]; exact he_neg
    have hnum : wR d - wR t₀ < 0 := by
      by_contra h
      push Not at h
      have : 0 ≤ (wR d - wR t₀) / (d - t₀) := div_nonneg h hden.le
      linarith
    rw [hwRt] at hnum
    linarith

  have hden₂ : 0 < c₂ - t₀ := by linarith
  have hlt : w c₂ < w t₀ := by
    have hdiv : (w c₂ - w t₀) / (c₂ - t₀) < 0 := by
      rw [← hd_val]; exact hwRd
    have hnum : w c₂ - w t₀ < 0 := by
      by_contra h
      push Not at h
      have : 0 ≤ (w c₂ - w t₀) / (c₂ - t₀) := div_nonneg h hden₂.le
      linarith
    linarith
  have hminc : w t₀ ≤ w c₂ := hmin c₂ ⟨ht₀c₂.le, hc₂b.le⟩
  linarith
end DiplomJump
