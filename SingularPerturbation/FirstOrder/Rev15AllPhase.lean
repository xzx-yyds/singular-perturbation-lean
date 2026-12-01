import SingularPerturbation.FirstOrder.Rev15Sync2

open Set Filter
open Diplom
open scoped Topology
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.RegularData
namespace DiplomPhysical.Pullback.Rev15
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem phi_variation_all_t_left (i : Inputs P φm φp p₀ E) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ t : ℝ, ∀ x : ℝ, x ∈ Icc (-1 : ℝ) (P.x0 t) →
      |x - P.x0 t| ≤ δ → |φm x t - φm (P.x0 t) t| ≤ η := by
  obtain ⟨δ, hδ, hmod⟩ := left_uniform_modulus_period (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) i hη
  refine ⟨δ, hδ, ?_⟩
  intro t x hx hxd
  obtain ⟨k, hk, hx0⟩ := choose_k_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t

  have hx1 : x ≤ 1 := by
    have := (i.h.geometry.interface_inside t).2
    linarith [hx.2]
  have hxle' : x ≤ P.x0 (t - k • P.T) := by rw [hx0]; exact hx.2
  have hmx : (x, t - k • P.T) ∈ leftPeriodSet P :=
    ⟨⟨⟨hx.1, hx1⟩, hk⟩, Set.mem_ofPred_eq.mpr hxle'⟩
  have hm0 : (P.x0 t, t - k • P.T) ∈ leftPeriodSet P :=
    ⟨⟨⟨(i.h.geometry.interface_inside t).1.le, (i.h.geometry.interface_inside t).2.le⟩, hk⟩,
      Set.mem_ofPred_eq.mpr (le_of_eq hx0.symm)⟩

  have hdist : |x - P.x0 t| ≤ δ := hxd
  have hper := hmod (t - k • P.T) hk x (P.x0 t) hmx hm0 hdist

  have h1 := phi_value_transport_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    i (x := x) hx.1 hx0 hx.2
  have h2 := phi_value_transport_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    i (x := P.x0 t) (k := k) (t := t) (i.h.geometry.interface_inside t).1.le hx0 le_rfl
  rw [← h1, ← h2]
  exact hper
end DiplomPhysical.Pullback.Rev15
