import SingularPerturbation.FirstOrder.R4Proof
import SingularPerturbation.FirstOrder.R6D
import SingularPerturbation.FirstOrder.R9Mass

open Set Filter MeasureTheory
open scoped Topology intervalIntegral
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.ThirdCoefficients
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.WeightedSource
open DiplomPhysical.Pullback.InterfaceJets
open DiplomPhysical.Pullback.HalfDecay
open DiplomPhysical.Pullback.TailComparison
open DiplomPhysical.Pullback.LayerForcing
open DiplomPhysical.Pullback.JointCThree
open DiplomPhysical.Pullback.FiniteLayerTime
open DiplomPhysical.Pullback.ProtoR4
open DiplomPhysical.Pullback.ProtoR4Proof
open DiplomPhysical.Pullback.ProtoR6D
open DiplomPhysical.Pullback.ProtoR9
namespace DiplomPhysical.Pullback.ProtoR9Phys
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
set_option maxHeartbeats 4000000 in
theorem r9_physical (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    (∀ t, HasDerivAt (massM (Hm P E φm Qm))
      (∫ x in Iic (0 : ℝ), deriv (fun s => Hm P E φm Qm x s) t) t) ∧
    (∀ t, HasDerivAt (massP (Hp P E φp Qp))
      (∫ x in Ioi (0 : ℝ), deriv (fun s => Hp P E φp Qp x s) t) t) ∧
    Function.Periodic (fun t => deriv (massM (Hm P E φm Qm)) t) P.T ∧
    Function.Periodic (fun t => deriv (massP (Hp P E φp Qp)) t) P.T ∧
    (∃ C' > 0, ∃ k' > 0, ∀ t,
      |deriv (massM (Hm P E φm Qm)) t| ≤ C' / k' ∧
      |deriv (massP (Hp P E φp Qp)) t| ≤ C' / k') := by

  obtain ⟨B, hB, kB, hkB, dec⟩ := physical_source_decay i.h i.hE i.hx i.hum i.hup i.hAm i.sAm
    i.pAm i.hfm i.sfm i.pfm i.hAp i.sAp i.pAp i.hfp i.sfp i.pfp i.tr i.ph

  obtain ⟨C, hC, kD, hkD, hbd⟩ :=
    H_deriv_exp_of_r4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q
      (r4_proved P φm φp Qm Qp p₀ E)

  have hcontM : ContinuousOn (Function.uncurry (Hm P E φm Qm)) (Iic 0 ×ˢ univ) :=
    (left_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).rhs.cont
  have hperM : ∀ x ∈ Iic (0 : ℝ), Function.Periodic (Hm P E φm Qm x) P.T :=
    (left_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).rhs.per
  have hcontP : ContinuousOn (Function.uncurry (Hp P E φp Qp)) (Ici 0 ×ˢ univ) :=
    (right_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).rhs.cont
  have hperP : ∀ x ∈ Ici (0 : ℝ), Function.Periodic (Hp P E φp Qp x) P.T :=
    (right_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).rhs.per

  have hderM : ∀ x t, x ≤ 0 →
      HasDerivAt (fun s => Hm P E φm Qm x s) (deriv (fun s => Hm P E φm Qm x s) t) t := by
    intro x t hx
    have h := Hm_hasDerivAt_of_r4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      i q (r4_proved P φm φp Qm Qp p₀ E) x t hx
    simpa only [h.deriv] using h
  have hderP : ∀ x t, 0 ≤ x →
      HasDerivAt (fun s => Hp P E φp Qp x s) (deriv (fun s => Hp P E φp Qp x s) t) t := by
    intro x t hx
    have h := Hp_hasDerivAt_of_r4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      i q (r4_proved P φm φp Qm Qp p₀ E) x t hx
    simpa only [h.deriv] using h

  have hbdM : ∀ t x, x ≤ 0 → |Hm P E φm Qm x t| ≤ B * Real.exp (-kB * |x|) := by
    intro t x hx
    exact (dec t (fun x => Qm x t) (fun x => Qp x t) (q.L t) (q.R t)).1 x hx
  have hbdP : ∀ t x, 0 ≤ x → |Hp P E φp Qp x t| ≤ B * Real.exp (-kB * x) := by
    intro t x hx
    have h := (dec t (fun x => Qm x t) (fun x => Qp x t) (q.L t) (q.R t)).2 x hx
    rwa [abs_of_nonneg hx] at h
  have hbdM' : ∀ t x, x ≤ 0 →
      |deriv (fun s => Hm P E φm Qm x s) t| ≤ C * Real.exp (-kD * |x|) := by
    intro t x hx
    exact (hbd t).1 x hx
  have hbdP' : ∀ t x, 0 ≤ x →
      |deriv (fun s => Hp P E φp Qp x s) t| ≤ C * Real.exp (-kD * x) := by
    intro t x hx
    have h := (hbd t).2 x hx
    rwa [abs_of_nonneg hx] at h

  have hmassM : ∀ t, HasDerivAt (massM (Hm P E φm Qm))
      (∫ x in Iic (0 : ℝ), deriv (fun s => Hm P E φm Qm x s) t) t := fun t =>
    massM_hasDerivAt (H := Hm P E φm Qm) hcontM hderM hbdM hbdM' hkB hkD t
  have hmassP : ∀ t, HasDerivAt (massP (Hp P E φp Qp))
      (∫ x in Ioi (0 : ℝ), deriv (fun s => Hp P E φp Qp x s) t) t := fun t =>
    massP_hasDerivAt (H := Hp P E φp Qp) hcontP hderP hbdP hbdP' hkB hkD t
  refine ⟨hmassM, hmassP, ?_, ?_, ?_⟩
  ·
    have hp := massM_deriv_periodic (H := Hm P E φm Qm) P.T hperM
    have heq : (fun t => deriv (massM (Hm P E φm Qm)) t)
        = (fun t => ∫ x in Iic (0 : ℝ), deriv (fun s => Hm P E φm Qm x s) t) :=
      funext fun t => (hmassM t).deriv
    rw [heq]
    exact hp
  · have hp := massP_deriv_periodic (H := Hp P E φp Qp) P.T hperP
    have heq : (fun t => deriv (massP (Hp P E φp Qp)) t)
        = (fun t => ∫ x in Ioi (0 : ℝ), deriv (fun s => Hp P E φp Qp x s) t) :=
      funext fun t => (hmassP t).deriv
    rw [heq]
    exact hp
  ·
    refine ⟨C, hC, kD, hkD, fun t => ⟨?_, ?_⟩⟩
    · rw [(hmassM t).deriv]
      exact massM_deriv_bound (H := Hm P E φm Qm) hkD hcontM hderM hbdM' t
    · rw [(hmassP t).deriv]
      exact massP_deriv_bound (H := Hp P E φp Qp) hkD hcontP hderP hbdP' t
end DiplomPhysical.Pullback.ProtoR9Phys
