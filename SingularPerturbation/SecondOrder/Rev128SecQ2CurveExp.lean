import SingularPerturbation.SecondOrder.Rev128SecQ2TriTaylor

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularSideSolver
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.SideJets
open ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def coefA1 (P : EquationData) (E : ℝ) (side : Side) (t : ℝ)
    (q : (ℝ × ℝ) × ℝ) (ξ B : ℝ) : ℝ :=
  dirc P E side t (asl P side t) ((1, 0), 0) q * B
    + ξ * dirc P E side t (asl P side t) ((0, 1), 0) q
    + dirc P E side t (asl P side t) ((0, 0), 1) q
noncomputable def coefA2 (P : EquationData) (E : ℝ) (side : Side) (t : ℝ)
    (q : (ℝ × ℝ) × ℝ) (ξ B M : ℝ) : ℝ :=
  dirc P E side t (asl P side t) ((1, 0), 0) q * M
    + (2 : ℝ)⁻¹ * dirc P E side t (dirc P E side t (asl P side t) ((1, 0), 0)) ((1, 0), 0) q * B ^ 2
    + ξ * dirc P E side t (dirc P E side t (asl P side t) ((0, 1), 0)) ((1, 0), 0) q * B
    + dirc P E side t (dirc P E side t (asl P side t) ((0, 0), 1)) ((1, 0), 0) q * B
    + (2 : ℝ)⁻¹ * ξ ^ 2 * dirc P E side t (dirc P E side t (asl P side t) ((0, 1), 0)) ((0, 1), 0) q
    + ξ * dirc P E side t (dirc P E side t (asl P side t) ((0, 0), 1)) ((0, 1), 0) q
    + (2 : ℝ)⁻¹ * dirc P E side t (dirc P E side t (asl P side t) ((0, 0), 1)) ((0, 0), 1) q
noncomputable def coefF1 (P : EquationData) (E : ℝ) (side : Side) (t : ℝ)
    (q : (ℝ × ℝ) × ℝ) (ξ B : ℝ) : ℝ :=
  fdirc P E side t ((1, 0), 0) q * B + ξ * fdirc P E side t ((0, 1), 0) q
    + fdirc P E side t ((0, 0), 1) q
theorem mem_interior_sideInterval {side : Side} {t ξ s x' : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (hξ : ξ ∈ layerDomain side) (hs : 0 < s)
    (hxs : P.x0 t + s * ξ ∈ sideInterval P side t)
    (hx' : x' ∈ Ioo (min (P.x0 t) (P.x0 t + s * ξ)) (max (P.x0 t) (P.x0 t + s * ξ))) :
    x' ∈ interior (sideInterval P side t) := by
  have hX : P.x0 t ∈ Ioo (-1 : ℝ) 1 := i.toInputs.h.geometry.interface_inside t
  cases side with
  | minus =>
    have hξ0 : ξ ≤ 0 := hξ
    have hle : P.x0 t + s * ξ ≤ P.x0 t := by nlinarith
    rw [min_eq_right hle, max_eq_left hle] at hx'
    have hlow : -1 < x' := by
      have h1 : -1 ≤ P.x0 t + s * ξ := hxs.1
      linarith [hx'.1]
    show x' ∈ interior (Icc (-1 : ℝ) (P.x0 t))
    rw [interior_Icc]
    exact ⟨hlow, hx'.2⟩
  | plus =>
    have hξ0 : 0 ≤ ξ := hξ
    have hle : P.x0 t ≤ P.x0 t + s * ξ := by nlinarith
    rw [min_eq_left hle, max_eq_right hle] at hx'
    have hup : x' < 1 := by
      have h1 : P.x0 t + s * ξ ≤ 1 := hxs.2
      linarith [hx'.2]
    show x' ∈ interior (Icc (P.x0 t) (1 : ℝ))
    rw [interior_Icc]
    exact ⟨hx'.1, hup⟩
theorem mem_interior_stateInterval {u' u₀ u₁ : ℝ}
    (h₀ : u₀ ∈ Ioo P.stateLo P.stateHi) (h₁ : u₁ ∈ Icc P.stateLo P.stateHi)
    (h : u' ∈ Ioo (min u₀ u₁) (max u₀ u₁)) : u' ∈ interior (Icc P.stateLo P.stateHi) := by
  rw [interior_Icc]
  rcases le_total u₀ u₁ with hle | hle
  · rw [min_eq_left hle, max_eq_right hle] at h
    exact ⟨by linarith [h.1, h₀.1], by linarith [h.2, h₁.2]⟩
  · rw [min_eq_right hle, max_eq_left hle] at h
    exact ⟨by linarith [h.1, h₁.1], by linarith [h.2, h₀.2]⟩
theorem Ioo_subset_of_convex {C : Set ℝ} (hC : Convex ℝ C) {a b : ℝ} (ha : a ∈ C) (hb : b ∈ C) :
    Icc (min a b) (max a b) ⊆ C := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
    exact hC.ordConnected.out ha hb
  · rw [min_eq_right h, max_eq_left h]
    exact hC.ordConnected.out hb ha
end Rev128SecondOrderBarrier
