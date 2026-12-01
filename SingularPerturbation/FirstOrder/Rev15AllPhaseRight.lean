import SingularPerturbation.FirstOrder.Rev15AllPhase

open Set Filter
open Diplom
open scoped Topology
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.RegularData
namespace DiplomPhysical.Pullback.Rev15
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem phi_variation_all_t_right (i : Inputs P φm φp p₀ E) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ t : ℝ, ∀ x : ℝ, x ∈ Icc (P.x0 t) 1 →
      |x - P.x0 t| ≤ δ → |φp x t - φp (P.x0 t) t| ≤ η := by
  obtain ⟨δ, hδ, hmod⟩ := right_uniform_modulus_period (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) i hη
  refine ⟨δ, hδ, ?_⟩
  intro t x hx hxd
  obtain ⟨k, hk, hx0⟩ := choose_k_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t
  have hx1 : -1 ≤ x := by
    have := (i.h.geometry.interface_inside t).1
    linarith [hx.1]
  have hxge' : P.x0 (t - k • P.T) ≤ x := by rw [hx0]; exact hx.1
  have hmx : (x, t - k • P.T) ∈ rightPeriodSet P := ⟨⟨⟨hx1, hx.2⟩, hk⟩, Set.mem_ofPred_eq.mpr hxge'⟩
  have hm0 : (P.x0 t, t - k • P.T) ∈ rightPeriodSet P :=
    ⟨⟨⟨(i.h.geometry.interface_inside t).1.le, (i.h.geometry.interface_inside t).2.le⟩, hk⟩,
      Set.mem_ofPred_eq.mpr hx0.le⟩
  have hper := hmod (t - k • P.T) hk x (P.x0 t) hmx hm0 hxd
  have h1 := phi_value_transport_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    i (x := x) hx.2 hx0 hx.1
  have h2 := phi_value_transport_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    i (x := P.x0 t) (k := k) (t := t) (i.h.geometry.interface_inside t).2.le hx0 le_rfl
  rw [← h1, ← h2]
  exact hper
end DiplomPhysical.Pullback.Rev15
