import SingularPerturbation.FirstOrder.R17Left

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
namespace DiplomPhysical.Pullback.ProtoR18
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
set_option maxHeartbeats 4000000 in
theorem physLevel_abs_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ Pp ≥ 0, ∀ t, |physLevel P φm φp Qm Qp E t| ≤ Pp := by
  obtain ⟨B, hB, kB, hkB, dec⟩ := physical_source_decay i.h i.hE i.hx i.hum i.hup i.hAm i.sAm
    i.pAm i.hfm i.sfm i.pfm i.hAp i.sAp i.pAp i.hfp i.sfp i.pfp i.tr i.ph
  obtain ⟨δ, hδ, hgap⟩ := r10_physical (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q
  have hn : ∀ t, apF P φp Qp 0 t - amF P φm Qm 0 t ≠ 0 := by
    intro t h0
    have h := hgap t
    have hh : layerA P.Ap P.x0 φp Qp 0 t - layerA P.Am P.x0 φm Qm 0 t = 0 := h0
    rw [hh] at h
    linarith
  have hcp := level_regular (T := P.T) (B := B) (k := kB)
    (am := amF P φm Qm) (ap := apF P φp Qp)
    (axm := layerAx P.Am (Icc P.stateLo P.stateHi) P.x0 φm Qm)
    (axp := layerAx P.Ap (Icc P.stateLo P.stateHi) P.x0 φp Qp)
    (Hm := Hm P E φm Qm) (Hp := Hp P E φp Qp)
    (sm := traceS P.Am P.fm P.x0 φm) (sp := traceS P.Ap P.fp P.x0 φp)
    (vm := Vm P E φm) (vp := Vp P E φp)
    (left_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q)
    (right_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q)
    hkB (fun t x hx => (dec t (fun x => Qm x t) (fun x => Qp x t) (q.L t) (q.R t)).1 x hx)
    (fun t x hx => by
      have h := (dec t (fun x => Qm x t) (fun x => Qp x t) (q.L t) (q.R t)).2 x hx
      rwa [abs_of_nonneg hx] at h) hn
  exact bounded_phase i.h.geometry.period_pos hcp.1 hcp.2
set_option maxHeartbeats 4000000 in
theorem dPlus_abs_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ D0 ≥ 0, ∀ t, |dPlus P φm φp Qm Qp E t| ≤ D0 := by
  obtain ⟨Pp, hPp, bp⟩ := physLevel_abs_bound (P := P) (φm := φm) (φp := φp) (Qm := Qm)
    (Qp := Qp) (p₀ := p₀) (E := E) i q
  obtain ⟨Bv, hBv, bv⟩ := bounded_phase i.h.geometry.period_pos
    (right_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).cv
    (right_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).pv
  refine ⟨Pp + Bv, by positivity, fun t => ?_⟩
  have h : dPlus P φm φp Qm Qp E t = physLevel P φm φp Qm Qp E t - Vp P E φp t := rfl
  rw [h]
  exact (abs_sub _ _).trans (by linarith [bp t, bv t])
set_option maxHeartbeats 4000000 in
theorem dMinus_abs_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ D0 ≥ 0, ∀ t, |dMinus P φm φp Qm Qp E t| ≤ D0 := by
  obtain ⟨Pp, hPp, bp⟩ := physLevel_abs_bound (P := P) (φm := φm) (φp := φp) (Qm := Qm)
    (Qp := Qp) (p₀ := p₀) (E := E) i q
  obtain ⟨Bv, hBv, bv⟩ := bounded_phase i.h.geometry.period_pos
    (left_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).cv
    (left_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).pv
  refine ⟨Pp + Bv, by positivity, fun t => ?_⟩
  have h : dMinus P φm φp Qm Qp E t = physLevel P φm φp Qm Qp E t - Vm P E φm t := rfl
  rw [h]
  exact (abs_sub _ _).trans (by linarith [bp t, bv t])
theorem dPlus_deriv_abs_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ D1 ≥ 0, ∀ t, |physSlope P φm φp Qm Qp E t - dVp P E φp t| ≤ D1 := by
  obtain ⟨Cl, hCl, hL⟩ := physLevel_deriv_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q
  obtain ⟨Cv, hCv, hV⟩ := r7_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  refine ⟨Cl + Cv, by positivity, fun t => ?_⟩
  refine (abs_sub _ _).trans ?_
  have h1 : |physSlope P φm φp Qm Qp E t| ≤ Cl := by
    rw [← (physLevel_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q t).deriv]
    exact hL t
  have h2 : |dVp P E φp t| ≤ Cv := by
    rw [show dVp P E φp t = deriv (fun s => Vp P E φp s) t from
      (right_Vp_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t).deriv.symm]
    exact (hV t).2
  linarith
theorem dMinus_deriv_abs_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ D1 ≥ 0, ∀ t, |physSlope P φm φp Qm Qp E t - dVm P E φm t| ≤ D1 := by
  obtain ⟨Cl, hCl, hL⟩ := physLevel_deriv_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q
  obtain ⟨Cv, hCv, hV⟩ := r7_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  refine ⟨Cl + Cv, by positivity, fun t => ?_⟩
  refine (abs_sub _ _).trans ?_
  have h1 : |physSlope P φm φp Qm Qp E t| ≤ Cl := by
    rw [← (physLevel_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q t).deriv]
    exact hL t
  have h2 : |dVm P E φm t| ≤ Cv := by
    rw [show dVm P E φm t = deriv (fun s => Vm P E φm s) t from
      (left_Vm_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t).deriv.symm]
    exact (hV t).1
  linarith
end DiplomPhysical.Pullback.ProtoR18
