import SingularPerturbation.FirstOrder.R26A2iv

open Set Filter MeasureTheory
open scoped Topology intervalIntegral ContDiff
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.ThirdCoefficients
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.InterfaceJets
open DiplomPhysical.Pullback.HalfDecay
open DiplomPhysical.Pullback.HalfLineResponse
open DiplomPhysical.Pullback.TailComparison
open DiplomPhysical.Pullback.LayerForcing
open DiplomPhysical.Pullback.LayerTailSign
open DiplomPhysical.Pullback.JointCThree
open DiplomPhysical.Pullback.FiniteLayerTime
open DiplomPhysical.Pullback.WeightedSource
open DiplomPhysical.Pullback.ProtoR4Proof
open DiplomPhysical.Pullback.ProtoR4Fix
open DiplomPhysical.Pullback.ProtoR5
open DiplomPhysical.Pullback.ProtoR6B
open DiplomPhysical.Pullback.ProtoR6D
open DiplomPhysical.Pullback.ProtoR9
open DiplomPhysical.Pullback.ProtoR9Phys
open DiplomPhysical.Pullback.ProtoR10
open DiplomPhysical.Pullback.ProtoR10Gap
open DiplomPhysical.Pullback.ProtoR7Phys
open DiplomPhysical.Pullback.ProtoR11
open DiplomPhysical.Pullback.ProtoR12
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.SecondCoefficients
open DiplomPhysical.Pullback.JointCTwo
open ParameterDerivativeContract
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR24
open DiplomPhysical.Pullback.ProtoR25
open DiplomPhysical.Pullback.ProtoR26
namespace DiplomPhysical.Pullback.ProtoR27
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def Wm (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E : ℝ) (ε : ℝ) : ℝ → ℝ :=
  fun t => traceS P.Am P.fm P.x0 φm t
    + deriv (fun ξ => Qm ξ t) 0 / ε
    + leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E) 0 t
    + ε * wLeft P φm E t
noncomputable def branchM (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E : ℝ) (ε : ℝ) : ℝ → ℝ → ℝ :=
  fun x t => φm x t + Qm ((x - P.x0 t) / ε) t
    + ε * (regM P φm E x t
        + leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E)
            ((x - P.x0 t) / ε) t)
set_option maxHeartbeats 8000000 in
theorem branchM_hasDerivWithinAt (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivWithinAt (fun x => branchM P φm φp Qm Qp E ε x t) (Wm P φm φp Qm Qp E ε t)
      (Icc (-1) (P.x0 t)) (P.x0 t) := by
  have h13 : (1 : ℕ∞ω) ≤ 3 := by norm_num

  have hφ : HasDerivWithinAt (fun x => φm x t) (traceS P.Am P.fm P.x0 φm t)
      (Icc (-1) (P.x0 t)) (P.x0 t) :=
    left_trace_slope (P := P) (φm := φm) (φp := φp) i.h (i.sAm.of_le h13) (i.sfm.of_le h13) t

  have hx : HasDerivAt (fun x : ℝ => (x - P.x0 t) / ε) (1 / ε) (P.x0 t) :=
    ((hasDerivAt_id (P.x0 t)).sub_const (P.x0 t)).div_const ε
  have hmaps : MapsTo (fun x : ℝ => (x - P.x0 t) / ε) (Icc (-1) (P.x0 t)) (Iic 0) := by
    intro x hx2
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [hx2.2]) hε.le

  have hQ : HasDerivWithinAt (fun x => Qm ((x - P.x0 t) / ε) t) (deriv (fun ξ => Qm ξ t) 0 / ε)
      (Icc (-1) (P.x0 t)) (P.x0 t) := by
    have h0 := (q.L t).first_integral 0 le_rfl
    have hf : HasDerivWithinAt (fun ξ => Qm ξ t) (deriv (fun ξ => Qm ξ t) 0) (Iic 0) 0 := by
      have h' : HasDerivAt (fun ξ => Qm ξ t) (deriv (fun ξ => Qm ξ t) 0) 0 := by
        rw [h0.deriv]; exact h0
      exact h'.hasDerivWithinAt
    have hc := hf.comp_of_eq (P.x0 t) hx.hasDerivWithinAt hmaps (by simp)
    simpa only [Function.comp_def, div_eq_mul_inv, mul_one, one_mul] using hc

  have hY : HasDerivWithinAt (fun x => leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
        (dMinus P φm φp Qm Qp E) ((x - P.x0 t) / ε) t)
      (leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E) 0 t / ε)
      (Icc (-1) (P.x0 t)) (P.x0 t) := by
    have hJ := ((physical_first_order_of_fixed (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (Qm := Qm) (Qp := Qp) (E := E) i q).minus).spatial t 0 (by simp)
    have hf : HasDerivWithinAt (fun z => leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
        (dMinus P φm φp Qm Qp E) z t)
        (leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E) 0 t) (Iic 0) 0 :=
      hJ.1
    have hc := hf.comp_of_eq (P.x0 t) hx.hasDerivWithinAt hmaps (by simp)
    simpa only [Function.comp_def, div_eq_mul_inv, mul_one, one_mul] using hc

  have hreg := regM_hasDerivWithinAt_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t

  have hsum := ((hφ.add hQ).add ((hreg.add hY).const_mul ε))

  have hv : traceS P.Am P.fm P.x0 φm t + deriv (fun ξ => Qm ξ t) 0 / ε
        + ε * (wLeft P φm E t
            + leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E) 0 t / ε)
      = Wm P φm φp Qm Qp E ε t := by
    simp only [Wm]
    field_simp
    ring
  exact hv ▸ hsum
end DiplomPhysical.Pullback.ProtoR27
