import SingularPerturbation.FirstOrder.Rev15PeriodModulus

open Set Filter
open Diplom
open scoped Topology
open DiplomPhysical.Pullback.FirstMatch
namespace DiplomPhysical.Pullback.Rev15
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem x0_period_nsmul (i : Inputs P φm φp p₀ E) (τ : ℝ) (m : ℕ) :
    P.x0 (τ + m • P.T) = P.x0 τ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : P.x0 (τ + m • P.T + P.T) = P.x0 (τ + m • P.T) :=
      i.h.geometry.interface_periodic _
    rw [succ_nsmul, show τ + (m • P.T + P.T) = τ + m • P.T + P.T by ring, hstep, ih]
theorem phi_period_nsmul_left (i : Inputs P φm φp p₀ E) {x : ℝ} (hlo : -1 ≤ x) (τ : ℝ)
    (hup : x ≤ P.x0 τ) (m : ℕ) : φm x (τ + m • P.T) = φm x τ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hupm : x ≤ P.x0 (τ + m • P.T) := by
      rw [x0_period_nsmul (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i τ m]
      exact hup
    have hstep : φm x (τ + m • P.T + P.T) = φm x (τ + m • P.T) :=
      i.h.periodic_m (x, τ + m • P.T) ⟨hlo, hupm⟩
    have harg : τ + (m + 1 : ℕ) • P.T = τ + m • P.T + P.T := by
      rw [succ_nsmul]; ring
    rw [harg, hstep, ih]
theorem phi_period_nsmul_right (i : Inputs P φm φp p₀ E) {x : ℝ} (hup : x ≤ 1) (τ : ℝ)
    (hlo : P.x0 τ ≤ x) (m : ℕ) : φp x (τ + m • P.T) = φp x τ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hlom : P.x0 (τ + m • P.T) ≤ x := by
      rw [x0_period_nsmul (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i τ m]
      exact hlo
    have hstep : φp x (τ + m • P.T + P.T) = φp x (τ + m • P.T) :=
      i.h.periodic_p (x, τ + m • P.T) ⟨hlom, hup⟩
    have harg : τ + (m + 1 : ℕ) • P.T = τ + m • P.T + P.T := by
      rw [succ_nsmul]; ring
    rw [harg, hstep, ih]
end DiplomPhysical.Pullback.Rev15
