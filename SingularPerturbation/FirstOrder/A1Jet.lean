import SingularPerturbation.FirstOrder.A1StateWindow

open Set Filter
open Diplom
open scoped Topology
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR25
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.A1Loc
open DiplomPhysical.Pullback.A1P1
open DiplomPhysical.Pullback.A1StateWindow
namespace DiplomPhysical.Pullback.A1Jet
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem hasDerivWithinAt_mul_of_tendsto {g : ℝ → ℝ} {g0 δ : ℝ}
    (hg : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 g0)) :
    HasDerivWithinAt (fun s => s * g s) g0 (Ioo (0 : ℝ) δ) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hle : 𝓝[Ioo (0 : ℝ) δ] (0 : ℝ) ≤ 𝓝[>] (0 : ℝ) := by
    rw [nhdsWithin_le_iff]
    exact mem_of_superset self_mem_nhdsWithin (fun x hx => hx.1)
  have hsdiff : Ioo (0 : ℝ) δ \ {0} = Ioo (0 : ℝ) δ := by
    ext x
    constructor
    · rintro ⟨hx, -⟩; exact hx
    · intro hx; exact ⟨hx, ne_of_gt hx.1⟩
  rw [hsdiff]
  refine Tendsto.congr' ?_ (hg.mono_left hle)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : s ≠ 0 := ne_of_gt hs.1
  show g s = _root_.slope (fun s => s * g s) 0 s
  show g s = (s - 0)⁻¹ • (s * g s - 0 * g 0)
  rw [zero_mul, sub_zero, sub_zero, smul_eq_mul]
  field_simp
end DiplomPhysical.Pullback.A1Jet
