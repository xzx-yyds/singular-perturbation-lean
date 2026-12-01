import SingularPerturbation.FirstOrder.R37FullUn2
import SingularPerturbation.FirstOrder.Rev40OuterSlice

set_option autoImplicit false
open Set Filter
open scoped Topology intervalIntegral ContDiff
open Diplom
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.ThirdCoefficients
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.InterfaceJets
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.FiniteInterval
open DiplomPhysical.Pullback.FiniteLayerTime
open ParameterDerivativeContract
open DiplomPhysical.Pullback.ProtoR4Fix
open DiplomPhysical.Pullback.ProtoR12
open DiplomPhysical.Pullback.ProtoR26
open DiplomPhysical.Pullback.ProtoR23
namespace DiplomPhysical.Pullback.Rev41
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem four_term_fun (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε x t : ℝ} (hε : 0 < ε) (hx : x ∈ Ioo (P.x0 t) 1) :
    HasDerivAt
      (fun y => φp y t + Qp ((y - P.x0 t) / ε) t
        + ε * (regP P φp E y t
            + DiplomPhysical.Pullback.HalfLineResponse.outwardY
                (DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp)
                (DiplomPhysical.Pullback.FirstMatch.Hp P E φp Qp)
                (DiplomPhysical.Pullback.ProtoR12.dPlus P φm φp Qm Qp E) ((y - P.x0 t) / ε) t))
      ((fderivWithin ℝ (Function.uncurry φp) (rightClosed P.x0) (x, t)) (1, 0)
        + deriv (fun u => Qp u t) ((x - P.x0 t) / ε) * (1 / ε)
        + ε * ((fderivWithin ℝ (DiplomPhysical.Pullback.A1RightTime.VRight P E φp)
                DiplomPhysical.Pullback.JointVariation.strip
                ((x - 1) / (P.x0 t - 1), t)) (1, 0) / (P.x0 t - 1)
            + DiplomPhysical.Pullback.HalfLineResponse.outwardV
                (DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp)
                (DiplomPhysical.Pullback.FirstMatch.Hp P E φp Qp)
                (DiplomPhysical.Pullback.ProtoR12.dPlus P φm φp Qm Qp E)
                ((x - P.x0 t) / ε) t * (1 / ε))) x := by
  have ha : 0 < (x - P.x0 t) / ε := div_pos (by linarith [hx.1]) hε

  have hφ := DiplomPhysical.Pullback.Rev40.outer_slice_hasDerivAt (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i hx

  have hQdiff : DifferentiableAt ℝ (fun u => Qp u t) ((x - P.x0 t) / ε) :=
    (DiplomPhysical.Pullback.Rev39.Qp_spatial_right (P := P) (φm := φm) (φp := φp)
      (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q (ξ := (x - P.x0 t) / ε) (t := t)
      ha).differentiableAt
  have hinner : HasDerivAt (fun y : ℝ => (y - P.x0 t) / ε) (1 / ε) x :=
    DiplomPhysical.Pullback.Rev37.curve_layer (P := P) (x := x) (t := t) (ε := ε)
  have hQ : HasDerivAt (fun y => Qp ((y - P.x0 t) / ε) t)
      (deriv (fun u => Qp u t) ((x - P.x0 t) / ε) * (1 / ε)) x := by
    have h := hQdiff.hasDerivAt.comp x hinner
    simpa only [Function.comp_def] using h

  have hreg := DiplomPhysical.Pullback.Rev39.regP_spatial_right (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i (x := x) (t := t) hx

  have hY := DiplomPhysical.Pullback.ProtoR37.Y_compose_right (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q (ε := ε) hε
    (x := x) (t := t) hx.1
  exact (hφ.add hQ).add ((hreg.add hY).const_mul ε)
end DiplomPhysical.Pullback.Rev41
