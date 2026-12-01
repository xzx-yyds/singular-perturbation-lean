import SingularPerturbation.FirstOrder.R11Level

open Set Filter MeasureTheory
open scoped Topology intervalIntegral
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.ThirdCoefficients
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.InterfaceJets
open DiplomPhysical.Pullback.HalfDecay
open DiplomPhysical.Pullback.TailComparison
open DiplomPhysical.Pullback.LayerForcing
open DiplomPhysical.Pullback.JointCThree
open DiplomPhysical.Pullback.FiniteLayerTime
open DiplomPhysical.Pullback.WeightedSource
open DiplomPhysical.Pullback.ProtoR4Proof
open DiplomPhysical.Pullback.ProtoR6B
open DiplomPhysical.Pullback.ProtoR6D
open DiplomPhysical.Pullback.ProtoR7Phys
open DiplomPhysical.Pullback.ProtoR8
open DiplomPhysical.Pullback.ProtoR9
open DiplomPhysical.Pullback.ProtoR9Phys
open DiplomPhysical.Pullback.ProtoR10
open DiplomPhysical.Pullback.ProtoR10Gap
open DiplomPhysical.Pullback.ProtoR5
open DiplomPhysical.Pullback.ProtoR11
namespace DiplomPhysical.Pullback.ProtoR12
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable abbrev dMinus (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E : ℝ) : ℝ → ℝ :=
  fun t => physLevel P φm φp Qm Qp E t - Vm P E φm t
noncomputable abbrev dPlus (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E : ℝ) : ℝ → ℝ :=
  fun t => physLevel P φm φp Qm Qp E t - Vp P E φp t
theorem dMinus_hasDerivAt (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) (t : ℝ) :
    HasDerivAt (dMinus P φm φp Qm Qp E) (physSlope P φm φp Qm Qp E t - dVm P E φm t) t := by
  have h1 := physLevel_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q t
  have h2 := left_Vm_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t
  have h := h1.sub h2
  convert h using 1
theorem dPlus_hasDerivAt (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) (t : ℝ) :
    HasDerivAt (dPlus P φm φp Qm Qp E) (physSlope P φm φp Qm Qp E t - dVp P E φp t) t := by
  have h1 := physLevel_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q t
  have h2 := right_Vp_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t
  have h := h1.sub h2
  convert h using 1
theorem d_deriv_periodic (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    Function.Periodic (fun t => deriv (dMinus P φm φp Qm Qp E) t) P.T ∧
    Function.Periodic (fun t => deriv (dPlus P φm φp Qm Qp E) t) P.T := by
  have hpL := physLevel_deriv_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q
  have hpVm := period_deriv (left_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).pv
  have hpVp := period_deriv (right_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).pv
  constructor
  · have hfun : (fun t => deriv (dMinus P φm φp Qm Qp E) t)
        = (fun t => deriv (physLevel P φm φp Qm Qp E) t - deriv (fun s => Vm P E φm s) t) := by
      funext t
      rw [(dMinus_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q t).deriv,
        (physLevel_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q t).deriv,
        (left_Vm_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t).deriv]
    rw [hfun]
    intro t
    exact congrArg₂ (fun a b => a - b) (hpL t) (hpVm t)
  · have hfun : (fun t => deriv (dPlus P φm φp Qm Qp E) t)
        = (fun t => deriv (physLevel P φm φp Qm Qp E) t - deriv (fun s => Vp P E φp s) t) := by
      funext t
      rw [(dPlus_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q t).deriv,
        (physLevel_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q t).deriv,
        (right_Vp_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t).deriv]
    rw [hfun]
    intro t
    exact congrArg₂ (fun a b => a - b) (hpL t) (hpVp t)
theorem d_deriv_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C > 0, ∀ t,
      |deriv (dMinus P φm φp Qm Qp E) t| ≤ C ∧
      |deriv (dPlus P φm φp Qm Qp E) t| ≤ C := by
  obtain ⟨Cl, hCl, hL⟩ := physLevel_deriv_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q
  obtain ⟨Cv, hCv, hV⟩ := r7_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  have hL' : ∀ t, |physSlope P φm φp Qm Qp E t| ≤ Cl := fun t => by
    rw [← (physLevel_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q t).deriv]
    exact hL t
  have hVm : ∀ t, |dVm P E φm t| ≤ Cv := fun t => by
    rw [show dVm P E φm t = deriv (fun s => Vm P E φm s) t from
      (left_Vm_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t).deriv.symm]
    exact (hV t).1
  have hVp : ∀ t, |dVp P E φp t| ≤ Cv := fun t => by
    rw [show dVp P E φp t = deriv (fun s => Vp P E φp s) t from
      (right_Vp_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t).deriv.symm]
    exact (hV t).2
  refine ⟨Cl + Cv + 1, by positivity, fun t => ⟨?_, ?_⟩⟩
  · rw [(dMinus_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q t).deriv]
    have h2 : |physSlope P φm φp Qm Qp E t - dVm P E φm t|
        ≤ |physSlope P φm φp Qm Qp E t| + |dVm P E φm t| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (physSlope P φm φp Qm Qp E t) (-(dVm P E φm t))
    have h1 : |physSlope P φm φp Qm Qp E t| + |dVm P E φm t| ≤ Cl + Cv :=
      add_le_add (hL' t) (hVm t)
    linarith [h2, h1]
  · rw [(dPlus_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q t).deriv]
    have h2 : |physSlope P φm φp Qm Qp E t - dVp P E φp t|
        ≤ |physSlope P φm φp Qm Qp E t| + |dVp P E φp t| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (physSlope P φm φp Qm Qp E t) (-(dVp P E φp t))
    have h1 : |physSlope P φm φp Qm Qp E t| + |dVp P E φp t| ≤ Cl + Cv :=
      add_le_add (hL' t) (hVp t)
    linarith [h2, h1]
theorem physLevel_eq_physicalLevel (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E : ℝ) :
    physLevel P φm φp Qm Qp E = physicalLevel P E φm φp Qm Qp := rfl
theorem dMinus_eq (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E : ℝ) :
    dMinus P φm φp Qm Qp E
      = fun t => physicalLevel P E φm φp Qm Qp t - Vm P E φm t := rfl
theorem dPlus_eq (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E : ℝ) :
    dPlus P φm φp Qm Qp E
      = fun t => physicalLevel P E φm φp Qm Qp t - Vp P E φp t := rfl
end DiplomPhysical.Pullback.ProtoR12
