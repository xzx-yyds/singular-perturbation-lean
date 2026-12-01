import SingularPerturbation.FirstOrder.R21Left

open Set Filter MeasureTheory
open scoped Topology intervalIntegral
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
open DiplomPhysical.Pullback.ProtoR13
open DiplomPhysical.Pullback.ProtoR15
open DiplomPhysical.Pullback.ProtoR16
open DiplomPhysical.Pullback.ProtoR17
open DiplomPhysical.Pullback.ProtoR17b
open DiplomPhysical.Pullback.ProtoR17e
open DiplomPhysical.Pullback.ProtoR18
open DiplomPhysical.Pullback.ProtoR19
open DiplomPhysical.Pullback.ProtoR20
open DiplomPhysical.Pullback.ProtoR21
namespace DiplomPhysical.Pullback.ProtoR22
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
set_option maxHeartbeats 4000000 in
theorem both_half_axes_uniform_decay (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C > 0, ∃ lam > 0,
      (∀ t,
          |deriv (fun t' => leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
            (dMinus P φm φp Qm Qp E) 0 t') t| ≤ C ∧
          |deriv (fun t' => outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp)
            (dPlus P φm φp Qm Qp E) 0 t') t| ≤ C) ∧
      ∀ t,
        (∀ ξ : ℝ, ξ ≤ 0 →
          |deriv (fun t' => leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
            (dMinus P φm φp Qm Qp E) ξ t') t| ≤ C * Real.exp (-lam * |ξ|)) ∧
        (∀ ξ : ℝ, 0 ≤ ξ →
          |deriv (fun t' => outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp)
            (dPlus P φm φp Qm Qp E) ξ t') t| ≤ C * Real.exp (-lam * |ξ|)) := by
  obtain ⟨Cm, hCm, lam_m, hlam_m, hbd_m⟩ := left_uniform_decay (P := P) (φm := φm) (φp := φp)
    (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E) i q
  obtain ⟨Cp, hCp, lam_p, hlam_p, hbd_p⟩ := right_uniform_decay (P := P) (φm := φm) (φp := φp)
    (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E) i q
  refine ⟨max Cm Cp, lt_of_lt_of_le hCm (le_max_left _ _),
    min lam_m lam_p, lt_min hlam_m hlam_p, ?_, ?_⟩
  · intro t
    constructor
    · have h := hbd_m 0 le_rfl t
      have h' : |deriv (fun t' => leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
            (dMinus P φm φp Qm Qp E) 0 t') t| ≤ Cm :=
        by simpa only [abs_zero, mul_zero, Real.exp_zero, mul_one] using h
      exact h'.trans (le_max_left _ _)
    · have h := hbd_p 0 le_rfl t
      have h' : |deriv (fun t' => outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp)
            (dPlus P φm φp Qm Qp E) 0 t') t| ≤ Cp :=
        by simpa only [abs_zero, mul_zero, Real.exp_zero, mul_one] using h
      exact h'.trans (le_max_right _ _)
  · intro t
    constructor
    · intro ξ hξ
      have h := hbd_m ξ hξ t
      have e1 : Real.exp (-lam_m * |ξ|) ≤ Real.exp (-(min lam_m lam_p) * |ξ|) := by
        apply Real.exp_le_exp.mpr
        nlinarith [min_le_left lam_m lam_p, abs_nonneg ξ]
      calc |deriv (fun t' => leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
              (dMinus P φm φp Qm Qp E) ξ t') t|
          ≤ Cm * Real.exp (-lam_m * |ξ|) := h
        _ ≤ max Cm Cp * Real.exp (-(min lam_m lam_p) * |ξ|) :=
            mul_le_mul (le_max_left _ _) e1 (by positivity) (by positivity)
    · intro ξ hξ
      have h := hbd_p ξ hξ t
      have e1 : Real.exp (-lam_p * ξ) ≤ Real.exp (-(min lam_m lam_p) * ξ) := by
        apply Real.exp_le_exp.mpr
        nlinarith [min_le_right lam_m lam_p, hξ]
      calc |deriv (fun t' => outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp)
              (dPlus P φm φp Qm Qp E) ξ t') t|
          ≤ Cp * Real.exp (-lam_p * ξ) := h
        _ ≤ max Cm Cp * Real.exp (-(min lam_m lam_p) * ξ) :=
            mul_le_mul (le_max_right _ _) e1 (by positivity) (by positivity)
        _ = max Cm Cp * Real.exp (-(min lam_m lam_p) * |ξ|) := by rw [abs_of_nonneg hξ]
set_option maxHeartbeats 4000000 in
theorem a1_half_axes_prototype (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C > 0, ∃ lam > 0, ∀ t,
      (∀ ξ : ℝ, ξ ≤ 0 → ∃ d : ℝ,
        HasDerivAt (fun t' => leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
          (dMinus P φm φp Qm Qp E) ξ t') d t ∧ |d| ≤ C * Real.exp (-lam * |ξ|)) ∧
      (∀ ξ : ℝ, 0 ≤ ξ → ∃ d : ℝ,
        HasDerivAt (fun t' => outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp)
          (dPlus P φm φp Qm Qp E) ξ t') d t ∧ |d| ≤ C * Real.exp (-lam * |ξ|)) := by
  obtain ⟨C, hC, lam, hlam, _, hbd⟩ := both_half_axes_uniform_decay (P := P) (φm := φm)
    (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E) i q
  refine ⟨C, hC, lam, hlam, fun t => ⟨?_, ?_⟩⟩
  · intro ξ hξ
    have h := leftY_hasDerivAt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) i q hξ t
    exact ⟨_, h, by rw [← h.deriv]; exact (hbd t).1 ξ hξ⟩
  · intro ξ hξ
    have h := right_response_hasDerivAt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) i q hξ t
    exact ⟨_, h, by rw [← h.deriv]; exact (hbd t).2 ξ hξ⟩
end DiplomPhysical.Pullback.ProtoR22
