import SingularPerturbation.FirstOrder.A1P1
import SingularPerturbation.FirstOrder.A1Slope

open Set Filter
open Diplom
open scoped Topology
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.A1P1
open DiplomPhysical.Pullback.A1Slope
namespace DiplomPhysical.Pullback.A1Spatial
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem deriv_phiM_path_tendsto (i : Inputs P φm φp p₀ E) (t : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    Tendsto (fun s : ℝ => deriv (fun y => φm y t) (P.x0 t + s * ξ))
      (𝓝[>] (0 : ℝ)) (𝓝 (slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t)) := by
  have hxpath := path_tendsto_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t hξ
  have hslope := left_slope_tendsto (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t
  have hcomp := hslope.comp hxpath
  refine hcomp.congr' ?_

  have hneg : (0:ℝ) < -ξ := by linarith
  have hx1 : (-1:ℝ) < P.x0 t := (i.h.geometry.interface_inside t).1
  have hc : 0 < (P.x0 t + 1) / (-ξ) := div_pos (by linarith) hneg
  have hc' : Iio ((P.x0 t + 1) / (-ξ)) ∈ 𝓝[>] (0:ℝ) :=
    mem_of_superset (inter_mem_nhdsWithin (Ioi (0:ℝ)) (Iio_mem_nhds hc)) (fun s hs => hs.2)
  filter_upwards [hc', self_mem_nhdsWithin] with s hlt hs
  have hlo : (-1:ℝ) < P.x0 t + s * ξ := by
    have h1 : s * ξ > ((P.x0 t + 1) / (-ξ)) * ξ := mul_lt_mul_of_neg_right hlt hξ
    have h2 : ((P.x0 t + 1) / (-ξ)) * ξ = -(P.x0 t + 1) := by
      field_simp [hξ.ne]
    linarith
  have hhi : P.x0 t + s * ξ < P.x0 t := by
    have : s * ξ < 0 := mul_neg_of_pos_of_neg hs hξ
    linarith
  have hder := (i.h.ode_m (P.x0 t + s * ξ, t) ⟨hlo, hhi⟩).deriv
  simpa [Function.comp_def] using hder.symm
end DiplomPhysical.Pullback.A1Spatial
