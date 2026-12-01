import SingularPerturbation.FirstOrder.Rev15Composite

open Set Filter
open Diplom
open scoped Topology ContDiff
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR12
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.JointCThree
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.HalfLineResponse
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.Rev15
open ParameterDerivativeContract
namespace DiplomPhysical.Pullback.Rev15
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem x0_shift_min (i : Inputs P φm φp p₀ E) : ∃ m > 0, ∀ t, m ≤ P.x0 t + 1 := by
  have hT : 0 < P.T := i.h.geometry.period_pos
  have hcont : Continuous (fun t => P.x0 t + 1) := i.h.geometry.interface_continuous.add continuous_const
  have hper : Function.Periodic (fun t => P.x0 t + 1) P.T :=
    fun t => by simp only [i.h.geometry.interface_periodic t]
  have hK : IsCompact (Icc (0:ℝ) P.T) := isCompact_Icc
  have hne : (Icc (0:ℝ) P.T).Nonempty := ⟨0, ⟨le_rfl, hT.le⟩⟩
  obtain ⟨t₀, ht₀, hmin⟩ := hK.exists_isMinOn hne hcont.continuousOn
  have hpos : 0 < P.x0 t₀ + 1 := by
    have := (i.h.geometry.interface_inside t₀).1
    linarith
  refine ⟨P.x0 t₀ + 1, hpos, ?_⟩
  intro t
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico hT t 0
  have ht : t - k • P.T ∈ Icc (0:ℝ) P.T := ⟨hk.1, by simpa using hk.2.le⟩
  have hx0per : Function.Periodic P.x0 P.T := i.h.geometry.interface_periodic
  calc P.x0 t₀ + 1 ≤ P.x0 (t - k • P.T) + 1 := hmin ht
    _ = P.x0 t + 1 := by rw [hx0per.sub_zsmul_eq k]
end DiplomPhysical.Pullback.Rev15
