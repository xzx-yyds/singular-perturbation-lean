import SingularPerturbation.FirstOrder.Rev15PeriodModulus

open Set Filter
open Diplom
open scoped Topology
open DiplomPhysical.Pullback.FirstMatch
namespace DiplomPhysical.Pullback.Rev15
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def gLeft (P : EquationData) (φm : ℝ → ℝ → ℝ) (x c : ℝ) : ℝ → ℝ :=
  fun τ => if x ≤ P.x0 τ then φm x τ else c
noncomputable def gRight (P : EquationData) (φp : ℝ → ℝ → ℝ) (x c : ℝ) : ℝ → ℝ :=
  fun τ => if P.x0 τ ≤ x then φp x τ else c
theorem gLeft_periodic (i : Inputs P φm φp p₀ E) {x c : ℝ} (hlo : -1 ≤ x) :
    Function.Periodic (gLeft P φm x c) P.T := by
  intro τ
  have hmem : (x ≤ P.x0 (τ + P.T)) ↔ (x ≤ P.x0 τ) := by
    rw [i.h.geometry.interface_periodic τ]
  by_cases h : x ≤ P.x0 τ
  · have h' : x ≤ P.x0 (τ + P.T) := hmem.mpr h
    have h1 : gLeft P φm x c (τ + P.T) = φm x (τ + P.T) := by
      simp only [gLeft, ite_eq_left h']
    have h2 : gLeft P φm x c τ = φm x τ := by simp only [gLeft, ite_eq_left h]
    rw [h1, h2]
    exact i.h.periodic_m (x, τ) ⟨hlo, h⟩
  · have h' : ¬ (x ≤ P.x0 (τ + P.T)) := fun hh => h (hmem.mp hh)
    simp only [gLeft, ite_eq_right h', ite_eq_right h]
theorem gRight_periodic (i : Inputs P φm φp p₀ E) {x c : ℝ} (hhi : x ≤ 1) :
    Function.Periodic (gRight P φp x c) P.T := by
  intro τ
  have hmem : (P.x0 (τ + P.T) ≤ x) ↔ (P.x0 τ ≤ x) := by
    rw [i.h.geometry.interface_periodic τ]
  by_cases h : P.x0 τ ≤ x
  · have h' : P.x0 (τ + P.T) ≤ x := hmem.mpr h
    have h1 : gRight P φp x c (τ + P.T) = φp x (τ + P.T) := by
      simp only [gRight, ite_eq_left h']
    have h2 : gRight P φp x c τ = φp x τ := by simp only [gRight, ite_eq_left h]
    rw [h1, h2]
    exact i.h.periodic_p (x, τ) ⟨h, hhi⟩
  · have h' : ¬ (P.x0 (τ + P.T) ≤ x) := fun hh => h (hmem.mp hh)
    simp only [gRight, ite_eq_right h', ite_eq_right h]
end DiplomPhysical.Pullback.Rev15
