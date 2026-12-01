import SingularPerturbation.FirstOrder.Rev15Tail

open Set Filter
open Diplom
open scoped Topology
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.RegularData
namespace DiplomPhysical.Pullback.Rev15
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem uniformExpTail_of_fixed (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    UniformExpTail (fun ξ t => Qm ξ t) (fun ξ t => Qp ξ t) := by
  obtain ⟨κ, hκ, H⟩ :=
    DiplomPhysical.Pullback.HalfDecay.physical_profile_decay i.h i.hx i.sAm i.sfm i.hum
      i.sAp i.sfp i.hup i.ip.1 i.ip.2 i.tr i.ph
  have hC : 0 < P.stateHi - P.stateLo := sub_pos.mpr (state_interval_nondegenerate i.h)
  refine ⟨⟨P.stateHi - P.stateLo, κ, hC, hκ, ?_⟩,
    ⟨P.stateHi - P.stateLo, κ, hC, hκ, ?_⟩⟩
  · intro t ξ hξ
    exact (H t (fun x => Qm x t) (fun x => Qp x t) (q.L t) (q.R t)).1 ξ hξ
  · intro t ξ hξ
    exact (H t (fun x => Qm x t) (fun x => Qp x t) (q.L t) (q.R t)).2 ξ hξ
theorem Q0_tail_uniform_of_fixed (i : Inputs P φm φp p₀ E)
    (q : Fixed P φm φp p₀ Qm Qp) {η : ℝ} (hη : 0 < η) :
    ∃ M > 0, (∀ t, ∀ ξ : ℝ, ξ ≤ -M → |Qm ξ t| ≤ η) ∧
      (∀ t, ∀ ξ : ℝ, M ≤ ξ → |Qp ξ t| ≤ η) :=
  Q0_tail_uniform (uniformExpTail_of_fixed (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q) hη
end DiplomPhysical.Pullback.Rev15
