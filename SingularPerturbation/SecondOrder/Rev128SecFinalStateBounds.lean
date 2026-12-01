import SingularPerturbation.SecondOrder.Rev128SecFinalOuterJets

set_option autoImplicit false
open Set Filter
open scoped Topology
namespace Rev128SecondOrderBarrier
theorem final_abs_sum4 (a b c d : ℝ) :
    |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  nlinarith [abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]
theorem final_abs_sum5 (a b c d e : ℝ) :
    |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| := by
  nlinarith [abs_add_le (a + b + c + d) e, abs_add_le (a + b + c) d,
    abs_add_le (a + b) c, abs_add_le a b]
theorem finalFar_error_bound
    {r v u σ m θ Q0 Q1 Q2 q0 τ q1 V U N C E : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hσ : |σ| = 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hv : |v| ≤ V) (hu : |u| ≤ U) (hn : |m| ≤ N)
    (hQ0 : |Q0| ≤ E) (hQ1 : |Q1| ≤ E) (hQ2 : |Q2| ≤ E)
    (hq0 : |q0| ≤ E) (hq1 : |q1| ≤ E) (hE0 : 0 ≤ E) (hEC : E ≤ C) :
    |r * v + r ^ 2 * u + σ * r ^ 2 * m +
      θ * (Q0 + r * Q1 + r ^ 2 * (Q2 + σ * q0) + σ * τ * r ^ 3 * q1)| ≤
      r * (V + U + N + 4 * C) + E := by
  have htri := final_abs_sum4 (r * v) (r ^ 2 * u) (σ * r ^ 2 * m)
    (θ * (Q0 + r * Q1 + r ^ 2 * (Q2 + σ * q0) + σ * τ * r ^ 3 * q1))
  have hgroup := final_abs_sum4 Q0 (r * Q1) (r ^ 2 * (Q2 + σ * q0))
    (σ * τ * r ^ 3 * q1)
  have hinner : |Q2 + σ * q0| ≤ |Q2| + |σ * q0| := abs_add_le _ _
  simp only [abs_mul, hσ, one_mul] at hinner
  have hr2 : r ^ 2 ≤ r := by nlinarith
  have hr3 : r ^ 3 ≤ r := by nlinarith [sq_nonneg r]
  have h1 : r * |v| ≤ r * V := mul_le_mul_of_nonneg_left hv hr0
  have h2 : r ^ 2 * |u| ≤ r ^ 2 * U := mul_le_mul_of_nonneg_left hu (sq_nonneg r)
  have h3 : r ^ 2 * |m| ≤ r ^ 2 * N := mul_le_mul_of_nonneg_left hn (sq_nonneg r)
  have hq1' : r * |Q1| ≤ r * E := mul_le_mul_of_nonneg_left hQ1 hr0
  have hqi : |Q2 + σ * q0| ≤ 2 * E := by nlinarith
  have hq2' : r ^ 2 * |Q2 + σ * q0| ≤ r ^ 2 * (2 * E) :=
    mul_le_mul_of_nonneg_left hqi (sq_nonneg r)
  have hq1bar' : r ^ 3 * |q1| ≤ r ^ 3 * E :=
    mul_le_mul_of_nonneg_left hq1 (by positivity)
  have hqbar : τ * (r ^ 3 * |q1|) ≤ r ^ 3 * E := by
    calc
      τ * (r ^ 3 * |q1|) ≤ τ * (r ^ 3 * E) := mul_le_mul_of_nonneg_left hq1bar' hτ0
      _ ≤ 1 * (r ^ 3 * E) := mul_le_mul_of_nonneg_right hτ1 (by positivity)
      _ = r ^ 3 * E := one_mul _
  have hC0 : 0 ≤ C := hE0.trans hEC
  have hgroupBound : |Q0 + r * Q1 + r ^ 2 * (Q2 + σ * q0) + σ * τ * r ^ 3 * q1| ≤
      E + 4 * r * C := by
    simp only [abs_mul, abs_pow, hσ, abs_of_nonneg hr0, abs_of_nonneg hτ0,
      one_mul] at hgroup
    nlinarith
  have hθbound : θ * |Q0 + r * Q1 + r ^ 2 * (Q2 + σ * q0) + σ * τ * r ^ 3 * q1| ≤
      E + 4 * r * C := by
    calc
      _ ≤ θ * (E + 4 * r * C) := mul_le_mul_of_nonneg_left hgroupBound hθ0
      _ ≤ 1 * (E + 4 * r * C) := mul_le_mul_of_nonneg_right hθ1 (by positivity)
      _ = E + 4 * r * C := one_mul _
  have hV0 : 0 ≤ V := (abs_nonneg v).trans hv
  have hU0 : 0 ≤ U := (abs_nonneg u).trans hu
  have hN0 : 0 ≤ N := (abs_nonneg m).trans hn
  simp only [abs_mul, abs_pow, hσ, abs_of_nonneg hr0, abs_of_nonneg hθ0,
    one_mul] at htri
  calc
    _ ≤ r * |v| + r ^ 2 * |u| + r ^ 2 * |m| +
        θ * |Q0 + r * Q1 + r ^ 2 * (Q2 + σ * q0) + σ * τ * r ^ 3 * q1| := htri
    _ ≤ r * V + r ^ 2 * U + r ^ 2 * N + (E + 4 * r * C) := by nlinarith
    _ ≤ r * (V + U + N + 4 * C) + E := by
      nlinarith [mul_le_mul_of_nonneg_right hr2 hU0, mul_le_mul_of_nonneg_right hr2 hN0]
theorem finalNear_error_bound
    {a r v u σ m θ Q1 Q2 q0 τ q1 F M V U N C E : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hσ : |σ| = 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (ha : |a| ≤ F * (r * M)) (hv : |v| ≤ V) (hu : |u| ≤ U) (hn : |m| ≤ N)
    (hQ1 : |Q1| ≤ E) (hQ2 : |Q2| ≤ E) (hq0 : |q0| ≤ E) (hq1 : |q1| ≤ E)
    (hE0 : 0 ≤ E) (hEC : E ≤ C) :
    |a + r * v + r ^ 2 * u + σ * r ^ 2 * m +
      θ * (r * Q1 + r ^ 2 * (Q2 + σ * q0) + σ * τ * r ^ 3 * q1)| ≤
      r * (F * M + V + U + N + 4 * C) := by
  have htri := final_abs_sum5 a (r * v) (r ^ 2 * u) (σ * r ^ 2 * m)
    (θ * (r * Q1 + r ^ 2 * (Q2 + σ * q0) + σ * τ * r ^ 3 * q1))
  have hgroup := final_abs_sum4 (r * Q1) (r ^ 2 * (Q2 + σ * q0))
    (σ * τ * r ^ 3 * q1) 0
  have hinner : |Q2 + σ * q0| ≤ |Q2| + |σ * q0| := abs_add_le _ _
  simp only [abs_mul, hσ, one_mul] at hinner
  have hgroup' : |r * Q1 + r ^ 2 * (Q2 + σ * q0) + σ * τ * r ^ 3 * q1| ≤
      |r * Q1| + |r ^ 2 * (Q2 + σ * q0)| + |σ * τ * r ^ 3 * q1| := by
    simpa using hgroup
  have hr2 : r ^ 2 ≤ r := by nlinarith
  have hr3 : r ^ 3 ≤ r := by nlinarith [sq_nonneg r]
  have h1 : r * |v| ≤ r * V := mul_le_mul_of_nonneg_left hv hr0
  have h2 : r ^ 2 * |u| ≤ r ^ 2 * U := mul_le_mul_of_nonneg_left hu (sq_nonneg r)
  have h3 : r ^ 2 * |m| ≤ r ^ 2 * N := mul_le_mul_of_nonneg_left hn (sq_nonneg r)
  have hq1' : r * |Q1| ≤ r * E := mul_le_mul_of_nonneg_left hQ1 hr0
  have hqi : |Q2 + σ * q0| ≤ 2 * E := by nlinarith
  have hq2' : r ^ 2 * |Q2 + σ * q0| ≤ r ^ 2 * (2 * E) :=
    mul_le_mul_of_nonneg_left hqi (sq_nonneg r)
  have hq1bar' : r ^ 3 * |q1| ≤ r ^ 3 * E :=
    mul_le_mul_of_nonneg_left hq1 (by positivity)
  have hqbar : τ * (r ^ 3 * |q1|) ≤ r ^ 3 * E := by
    calc
      τ * (r ^ 3 * |q1|) ≤ τ * (r ^ 3 * E) := mul_le_mul_of_nonneg_left hq1bar' hτ0
      _ ≤ 1 * (r ^ 3 * E) := mul_le_mul_of_nonneg_right hτ1 (by positivity)
      _ = r ^ 3 * E := one_mul _
  have hC0 : 0 ≤ C := hE0.trans hEC
  have hgroupBound : |r * Q1 + r ^ 2 * (Q2 + σ * q0) + σ * τ * r ^ 3 * q1| ≤
      4 * r * C := by
    simp only [abs_mul, abs_pow, hσ, abs_of_nonneg hr0, abs_of_nonneg hτ0,
      one_mul] at hgroup'
    nlinarith
  have hθbound : θ * |r * Q1 + r ^ 2 * (Q2 + σ * q0) + σ * τ * r ^ 3 * q1| ≤
      4 * r * C := by
    calc
      _ ≤ θ * (4 * r * C) := mul_le_mul_of_nonneg_left hgroupBound hθ0
      _ ≤ 1 * (4 * r * C) := mul_le_mul_of_nonneg_right hθ1 (by positivity)
      _ = 4 * r * C := one_mul _
  have hV0 : 0 ≤ V := (abs_nonneg v).trans hv
  have hU0 : 0 ≤ U := (abs_nonneg u).trans hu
  have hN0 : 0 ≤ N := (abs_nonneg m).trans hn
  simp only [abs_mul, abs_pow, hσ, abs_of_nonneg hr0, abs_of_nonneg hθ0,
    one_mul] at htri
  calc
    _ ≤ |a| + r * |v| + r ^ 2 * |u| + r ^ 2 * |m| +
        θ * |r * Q1 + r ^ 2 * (Q2 + σ * q0) + σ * τ * r ^ 3 * q1| := htri
    _ ≤ F * (r * M) + r * V + r ^ 2 * U + r ^ 2 * N + 4 * r * C := by nlinarith
    _ ≤ r * (F * M + V + U + N + 4 * C) := by
      nlinarith [mul_le_mul_of_nonneg_right hr2 hU0, mul_le_mul_of_nonneg_right hr2 hN0]
end Rev128SecondOrderBarrier
