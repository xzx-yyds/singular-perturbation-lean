import SingularPerturbation.FirstOrder.R39FinalBound
import SingularPerturbation.FirstOrder.Rev107UxixiExpand
import SingularPerturbation.FirstOrder.Rev117Ut2

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
open Diplom DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstMatch DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.ThirdCoefficients DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.InterfaceJets DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.FiniteInterval DiplomPhysical.Pullback.FiniteLayerTime
open ParameterDerivativeContract DiplomPhysical.Pullback.ProtoR4Fix
open DiplomPhysical.Pullback.ProtoR12 DiplomPhysical.Pullback.ProtoR26
open DiplomPhysical.Pullback.ProtoR23
namespace DiplomPhysical.Pullback.Rev118RegPxx
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem regRatioR_periodic (i : Inputs P φm φp p₀ E) :
    ∀ p ∈ strip,
      DiplomPhysical.Pullback.A1RightUxixi.regRatioR P φp E p.1 (p.2 + P.T)
        = DiplomPhysical.Pullback.A1RightUxixi.regRatioR P φp E p.1 p.2 := by
  intro p hp
  have hWR : DiplomPhysical.Pullback.ProtoR39.WR P φp E p.1 (p.2 + P.T)
      = DiplomPhysical.Pullback.ProtoR39.WR P φp E p.1 p.2 :=
    (DiplomPhysical.Pullback.ProtoR39.dataR_periodic (P := P) (φm := φm) (φp := φp)
      (p₀ := p₀) (E := E) i p.1 hp.1).2 p.2
  have hSR : DiplomPhysical.Pullback.ProtoR39.SR P φp E p.1 (p.2 + P.T)
      = DiplomPhysical.Pullback.ProtoR39.SR P φp E p.1 p.2 :=
    (DiplomPhysical.Pullback.ProtoR39.dataR_periodic (P := P) (φm := φm) (φp := φp)
      (p₀ := p₀) (E := E) i p.1 hp.1).1 p.2
  have hAR : DiplomPhysical.Pullback.ProtoR39.AR P φp p.1 (p.2 + P.T)
      = DiplomPhysical.Pullback.ProtoR39.AR P φp p.1 p.2 :=
    DiplomPhysical.Pullback.ProtoR39.AR_periodic (P := P) (φm := φm) (φp := φp)
      (p₀ := p₀) (E := E) i p.1 hp.1 p.2
  have hAlpha : DiplomPhysical.Pullback.ProtoR7Phys.alphaR P E φp p.1 (p.2 + P.T)
      = DiplomPhysical.Pullback.ProtoR7Phys.alphaR P E φp p.1 p.2 := by
    have heq : ∀ u : ℝ, DiplomPhysical.Pullback.ProtoR7Phys.alphaR P E φp p.1 u
        = (-(P.x0 u - 1)) * DiplomPhysical.Pullback.ProtoR39.WR P φp E p.1 u
            / DiplomPhysical.Pullback.ProtoR39.AR P φp p.1 u := by
      intro u
      simp only [DiplomPhysical.Pullback.ProtoR7Phys.alphaR,
        DiplomPhysical.Pullback.ProtoR39.WR, DiplomPhysical.Pullback.ProtoR39.AR,
        RegularData.weightA, RegularData.graph, RegularData.full, Function.uncurry_apply_pair]
    rw [heq, heq, i.h.geometry.interface_periodic p.2, hWR, hAR]
  have hBeta : DiplomPhysical.Pullback.ProtoR7Phys.betaR P E φp p.1 (p.2 + P.T)
      = DiplomPhysical.Pullback.ProtoR7Phys.betaR P E φp p.1 p.2 := by
    have heq : ∀ u : ℝ, DiplomPhysical.Pullback.ProtoR7Phys.betaR P E φp p.1 u
        = (P.x0 u - 1) * DiplomPhysical.Pullback.ProtoR39.SR P φp E p.1 u
            / DiplomPhysical.Pullback.ProtoR39.AR P φp p.1 u := by
      intro u
      simp only [DiplomPhysical.Pullback.ProtoR7Phys.betaR,
        DiplomPhysical.Pullback.ProtoR39.SR, DiplomPhysical.Pullback.ProtoR39.AR,
        RegularData.weightA, RegularData.graph, RegularData.full, Function.uncurry_apply_pair]
    rw [heq, heq, i.h.geometry.interface_periodic p.2, hSR, hAR]
  have hSol : regSolP P φp E p.1 (p.2 + P.T) = regSolP P φp E p.1 p.2 :=
    DiplomPhysical.Pullback.ProtoR39.regSolP_periodic (P := P) (φm := φm) (φp := φp)
      (p₀ := p₀) (E := E) i p.1 hp.1 p.2
  simp only [DiplomPhysical.Pullback.A1RightUxixi.regRatioR,
    DiplomPhysical.Pullback.A1RightUxixi.regJetR, hAlpha, hBeta, hSol,
    i.h.geometry.interface_periodic p.2]
theorem regP_xx_eq_strip_dir (i : Inputs P φm φp p₀ E) (t : ℝ) {X : ℝ}
    (hX : X ∈ Ioo (P.x0 t) 1) :
    deriv (fun x => deriv (fun y => regP P φp E y t) x) X
      = direction strip (fun p : ℝ × ℝ => DiplomPhysical.Pullback.A1RightUxixi.regRatioR P φp E p.1 p.2)
          ((1 : ℝ), (0 : ℝ)) (((X - 1) / (P.x0 t - 1)), t) * (1 / (P.x0 t - 1)) := by
  have heq := DiplomPhysical.Pullback.Rev107UxixiExpand.regP_deriv_eq_B_eventually
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i hX
  rw [heq.deriv_eq]
  exact (DiplomPhysical.Pullback.A1RightUxixi.physRegRatioRight_hasDerivAt
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t hX).deriv
theorem regP_xx_uniform_bound (i : Inputs P φm φp p₀ E) :
    ∃ C, 0 ≤ C ∧ ∀ t : ℝ, ∀ X : ℝ, X ∈ Ioo (P.x0 t) 1 →
      |deriv (fun x => deriv (fun y => regP P φp E y t) x) X| ≤ C := by
  let F : ℝ × ℝ → ℝ := fun p => DiplomPhysical.Pullback.A1RightUxixi.regRatioR P φp E p.1 p.2
  obtain ⟨Cr, hCr0, hCr⟩ := Rev116Regular.strip_fderiv_uniform (P := P) (F := F)
    i.h.geometry.period_pos
    (DiplomPhysical.Pullback.A1RightUxixi.regRatioR_contDiffOn_one (P := P) (φm := φm)
      (φp := φp) (p₀ := p₀) (E := E) i)
    (regRatioR_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i)
  obtain ⟨c, hc, hcbound⟩ := DiplomPhysical.Pullback.Rev78.one_sub_x0_lower (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i
  refine ⟨Cr / c, div_nonneg hCr0 hc.le, fun t X hX => ?_⟩
  rw [regP_xx_eq_strip_dir (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t hX]
  let z : ℝ := (X - 1) / (P.x0 t - 1)
  have hz : (z, t) ∈ strip :=
    ⟨(DiplomPhysical.Pullback.ProtoR39.chartR_mem (P := P) (E := E) i hX).1, trivial⟩
  have hvnorm : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by
    simp only [Prod.norm_def, Real.norm_eq_abs, abs_one, abs_zero, max_eq_left zero_le_one]
  have hdir : |direction strip F ((1 : ℝ), (0 : ℝ)) (z, t)| ≤ Cr := by
    calc |direction strip F ((1 : ℝ), (0 : ℝ)) (z, t)|
        = ‖(fderivWithin ℝ F strip (z, t)) ((1 : ℝ), (0 : ℝ))‖ := by
            rw [Real.norm_eq_abs]; rfl
      _ ≤ ‖fderivWithin ℝ F strip (z, t)‖ * ‖((1 : ℝ), (0 : ℝ))‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderivWithin ℝ F strip (z, t)‖ := by rw [hvnorm, mul_one]
      _ ≤ Cr := hCr (z, t) hz
  have hden : P.x0 t - 1 < 0 := by linarith [(i.h.geometry.interface_inside t).2]
  have hinv_abs : |1 / (P.x0 t - 1)| = 1 / (1 - P.x0 t) := by
    rw [abs_div, abs_one, abs_of_neg hden]
    ring
  have hinv_le : |1 / (P.x0 t - 1)| ≤ 1 / c := by
    rw [hinv_abs]
    exact one_div_le_one_div_of_le hc (hcbound t)
  rw [abs_mul]
  calc |direction strip F ((1 : ℝ), (0 : ℝ)) (z, t)| * |1 / (P.x0 t - 1)|
      ≤ Cr * (1 / c) := mul_le_mul hdir hinv_le (abs_nonneg _) hCr0
    _ = Cr / c := by ring
end DiplomPhysical.Pullback.Rev118RegPxx
