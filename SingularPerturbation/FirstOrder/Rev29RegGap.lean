import SingularPerturbation.FirstOrder.R60RegTime
import SingularPerturbation.FirstOrder.Rev28ValueGap

open Set Filter
open scoped Topology
open Diplom DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR23
namespace DiplomPhysical.Pullback.Rev29
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem z_mem_right (i : Inputs P φm φp p₀ E) {x t : ℝ} (hx : x ∈ Ioo (P.x0 t) 1) :
    (x - 1) / (P.x0 t - 1) ∈ Ioo (0 : ℝ) 1 := by
  have hd1 : P.x0 t - 1 < 0 := by
    have := (i.h.geometry.interface_inside t).2
    linarith
  refine Set.mem_Ioo.mpr ⟨?_, ?_⟩
  · exact div_pos_of_neg_of_neg (by linarith [hx.2]) hd1
  · rw [div_lt_one_of_neg hd1]; linarith [hx.1]
theorem strip_nhds_right {z t : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    DiplomPhysical.Pullback.JointVariation.strip ∈ 𝓝 (z, t) :=
  prod_mem_nhds (Icc_mem_nhds hz.1 hz.2) univ_mem
end DiplomPhysical.Pullback.Rev29
