import SingularPerturbation.FirstOrder.R60RegTime

open Set Filter MeasureTheory
open Diplom
open scoped Topology intervalIntegral ContDiff
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.ThirdCoefficients
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.InterfaceJets
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.HalfLineResponse
open DiplomPhysical.Pullback.ProtoR12
open DiplomPhysical.FiniteInterval
open ParameterDerivativeContract
open DiplomPhysical.Pullback.ProtoR4Fix
open DiplomPhysical.Pullback.ProtoR7
open DiplomPhysical.Pullback.ProtoR7Phys
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR26
open DiplomPhysical.Pullback.ProtoR36
open DiplomPhysical.Pullback.ProtoR55
open DiplomPhysical.Pullback.ProtoR56
open DiplomPhysical.Pullback.ProtoR58
open DiplomPhysical.Pullback.ProtoR59
open DiplomPhysical.Pullback.ProtoR60
namespace DiplomPhysical.Pullback.ProtoR61
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
set_option maxHeartbeats 16000000 in
theorem hUt_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : x ∈ Ioo (-1) (P.x0 t)) :
    ∃ D : ℝ, HasDerivAt (fun s => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
      (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε x s) D t := by
  obtain ⟨Dφ, hφ⟩ := phi_fixed_x_time_left (P := P) (φm := φm) (φp := φp) (E := E) i hx
  obtain ⟨Dr, hr⟩ := regM_fixed_x_time (P := P) (φm := φm) (E := E) i q hx
  have hQ0 := movingQ0_left (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (E := E) i q hε hx
  have hQ1 := movingLayer_left (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (E := E) i q hε hx
  have hsum : HasDerivAt (fun s => φm x s + Qm ((x - P.x0 s) / ε) s
      + ε * (regM P φm E x s
        + leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E)
            ((x - P.x0 s) / ε) s)) _ t :=
    (hφ.add hQ0).add ((hr.add hQ1).const_mul ε)

  have hnb : ∀ᶠ s in 𝓝 t, x < P.x0 s :=
    i.h.geometry.interface_continuous.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hx.2)
  refine ⟨_, hsum.congr_of_eventuallyEq ?_⟩
  filter_upwards [hnb] with s hs
  exact Un2_eq_branch_left (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (E := E) hε hs
set_option maxHeartbeats 16000000 in
theorem hUt_right (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : x ∈ Ioo (P.x0 t) 1) :
    ∃ D : ℝ, HasDerivAt (fun s => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
      (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε x s) D t := by
  obtain ⟨Dφ, hφ⟩ := phi_fixed_x_time_right (P := P) (φm := φm) (φp := φp) (E := E) i hx
  obtain ⟨Dr, hr⟩ := regP_fixed_x_time (P := P) (φp := φp) (E := E) i q hx
  have hQ0 := movingQ0_right (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (E := E) i q hε hx
  have hQ1 := movingLayer_right (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (E := E) i q hε hx
  have hsum : HasDerivAt (fun s => φp x s + Qp ((x - P.x0 s) / ε) s
      + ε * (regP P φp E x s
        + outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E)
            ((x - P.x0 s) / ε) s)) _ t :=
    (hφ.add hQ0).add ((hr.add hQ1).const_mul ε)
  have hnb : ∀ᶠ s in 𝓝 t, P.x0 s < x :=
    i.h.geometry.interface_continuous.continuousAt.preimage_mem_nhds (Iio_mem_nhds hx.1)
  refine ⟨_, hsum.congr_of_eventuallyEq ?_⟩
  filter_upwards [hnb] with s hs
  exact Un2_eq_branch_right (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (E := E) hε hs
end DiplomPhysical.Pullback.ProtoR61
