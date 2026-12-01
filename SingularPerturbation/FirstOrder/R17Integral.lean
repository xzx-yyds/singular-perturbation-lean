import SingularPerturbation.FirstOrder.R17Integrand_frozen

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
open DiplomPhysical.Pullback.ProtoR11
open DiplomPhysical.Pullback.ProtoR12
open DiplomPhysical.Pullback.ProtoR13
open DiplomPhysical.Pullback.ProtoR15
open DiplomPhysical.Pullback.ProtoR16
open DiplomPhysical.Pullback.ProtoR17
open DiplomPhysical.Pullback.ProtoR17b
namespace DiplomPhysical.Pullback.ProtoR17b
set_option maxHeartbeats 8000000 in
theorem right_integral_hasDerivAt (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    HasDerivAt
      (fun t' => ∫ s in (0:ℝ)..r, rightK P φp Qp s r t'
        * tailFlux (fun z => Hp P E φp Qp z t') s)
      (∫ s in (0:ℝ)..r,
        (rightK P φp Qp s r t * ∫ z in s..r, deriv (fun v => layerA P.Ap P.x0 φp Qp z v) t)
            * tailFlux (fun z => Hp P E φp Qp z t) s
          + rightK P φp Qp s r t
              * (-(∫ x in Ioi s, deriv (fun v => Hp P E φp Qp x v) t))) t := by
  obtain ⟨B, hB, kB, hkB, dec⟩ := physical_source_decay i.h i.hE i.hx i.hum i.hup i.hAm i.sAm
    i.pAm i.hfm i.sfm i.pfm i.hAp i.sAp i.pAp i.hfp i.sfp i.pfp i.tr i.ph
  have hGbd : ∀ t' x, 0 ≤ x → |Hp P E φp Qp x t'| ≤ B * Real.exp (-kB * x) := by
    intro t' x hx
    have h := (dec t' (fun x => Qm x t') (fun x => Qp x t') (q.L t') (q.R t')).2 x hx
    rwa [abs_of_nonneg hx] at h
  have hperH : ∀ y ≥ 0, Function.Periodic (Hp P E φp Qp y) P.T :=
    (right_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).rhs.per
  have hKcont : ContinuousOn (fun p : ℝ × ℝ => rightK P φp Qp p.1 r p.2) (Ici 0 ×ˢ univ) :=
    rightK_continuousOn i q hr
  have hGcont : ContinuousOn (fun p : ℝ × ℝ => tailFlux (fun z => Hp P E φp Qp z p.2) p.1)
      (Ici 0 ×ˢ univ) :=
    (family_flux (H := Hp P E φp Qp)
      (right_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).rhs.cont hkB hGbd hperH).1
  have hcont : ContinuousOn
      (Function.uncurry (fun s t' => rightK P φp Qp s r t'
        * tailFlux (fun z => Hp P E φp Qp z t') s)) (uIcc 0 r ×ˢ univ) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => rightK P φp Qp p.1 r p.2) (uIcc 0 r ×ˢ univ) := by
      rw [uIcc_of_le hr]
      exact hKcont.mono (fun p hp => ⟨hp.1.1, hp.2⟩)
    have h2 : ContinuousOn (fun p : ℝ × ℝ => tailFlux (fun z => Hp P E φp Qp z p.2) p.1)
        (uIcc 0 r ×ˢ univ) := by
      rw [uIcc_of_le hr]
      exact hGcont.mono (fun p hp => ⟨hp.1.1, hp.2⟩)
    exact h1.mul h2
  obtain ⟨L, hL, hbdL⟩ := rightF_bound (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
    (p₀ := p₀) (E := E) i q hr
  have hmain := segment_integral_hasDerivAt
    (b := fun s t' => rightK P φp Qp s r t' * tailFlux (fun z => Hp P E φp Qp z t') s)
    (s := 0) (r := r) (B' := L) hr hcont
    (fun z u hz => rightF_hasDerivAt i q hr hz) hbdL t
  convert hmain using 1
  · funext t'
    exact intervalIntegral.integral_of_le hr
  · rw [intervalIntegral.integral_of_le hr]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc ?_
    intro s hs
    have hs' : s ∈ Icc 0 r := ⟨hs.1.le, hs.2⟩
    exact (rightF_deriv_eq i q hr (by simpa only [uIcc_of_le hr] using hs')).symm
set_option maxHeartbeats 8000000 in
theorem right_response_hasDerivAt (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    HasDerivAt
      (fun t' => outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E) r t')
      ((physSlope P φm φp Qm Qp E t - dVp P E φp t) * rightK P φp Qp 0 r t
        + dPlus P φm φp Qm Qp E t
            * (rightK P φp Qp 0 r t
                * ∫ z in (0:ℝ)..r, deriv (fun v => layerA P.Ap P.x0 φp Qp z v) t)
        + ∫ s in (0:ℝ)..r,
            (rightK P φp Qp s r t * ∫ z in s..r, deriv (fun v => layerA P.Ap P.x0 φp Qp z v) t)
                * tailFlux (fun z => Hp P E φp Qp z t) s
              + rightK P φp Qp s r t
                  * (-(∫ x in Ioi s, deriv (fun v => Hp P E φp Qp x v) t))) t := by
  have h1 := right_dK_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q hr t
  have h2 := right_integral_hasDerivAt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
    (p₀ := p₀) (E := E) i q hr t
  have h := h1.add h2
  have heq : (fun t' => outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp)
      (dPlus P φm φp Qm Qp E) r t')
      = (fun t' => dPlus P φm φp Qm Qp E t' * rightK P φp Qp 0 r t'
          + ∫ s in (0:ℝ)..r, rightK P φp Qp s r t'
              * tailFlux (fun z => Hp P E φp Qp z t') s) := by
    funext t'
    exact outwardY_decomp (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q hr t'
  rw [heq]
  exact h
end DiplomPhysical.Pullback.ProtoR17b
