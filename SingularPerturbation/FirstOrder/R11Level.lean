import SingularPerturbation.FirstOrder.R10Gap
import SingularPerturbation.FirstOrder.R5Proto
import SingularPerturbation.FirstOrder.R9Phys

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
open DiplomPhysical.Pullback.ProtoR9
open DiplomPhysical.Pullback.ProtoR9Phys
open DiplomPhysical.Pullback.ProtoR10
open DiplomPhysical.Pullback.ProtoR10Gap
open DiplomPhysical.Pullback.ProtoR5
open DiplomPhysical.Pullback.ProtoR7Phys
open DiplomPhysical.Pullback.ProtoR8
namespace DiplomPhysical.Pullback.ProtoR11
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def amF (P : EquationData) (φm Qm : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun x t => layerA P.Am P.x0 φm Qm x t
noncomputable def apF (P : EquationData) (φp Qp : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun x t => layerA P.Ap P.x0 φp Qp x t
noncomputable def levelNum (P : EquationData) (φm φp Qm Qp Hm Hp : ℝ → ℝ → ℝ)
    (sm sp vm vp : ℝ → ℝ) (t : ℝ) : ℝ :=
  sm t - sp t + apF P φp Qp 0 t * vp t - amF P φm Qm 0 t * vm t
    + massM Hm t + massP Hp t
noncomputable def levelDen (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  apF P φp Qp 0 t - amF P φm Qm 0 t
noncomputable def dAm (P : EquationData) (E : ℝ) (φm Qm : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  direction (box P.stateLo P.stateHi E (leftClosed P.x0)) (full P.Am)
    (((deriv (fun s => φm (P.x0 s) s) t + deriv (Qm 0) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))
    (((φm (P.x0 t) t + Qm 0 t), P.x0 t, t), (0 : ℝ))
noncomputable def dAp (P : EquationData) (E : ℝ) (φp Qp : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  direction (box P.stateLo P.stateHi E (rightClosed P.x0)) (full P.Ap)
    (((deriv (fun s => φp (P.x0 s) s) t + deriv (Qp 0) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))
    (((φp (P.x0 t) t + Qp 0 t), P.x0 t, t), (0 : ℝ))
noncomputable def levelNumSlope (P : EquationData) (E : ℝ) (φm φp Qm Qp Hm Hp : ℝ → ℝ → ℝ)
    (_sm _sp vm vp : ℝ → ℝ) (t : ℝ) : ℝ :=
  rate P E P.Am P.fm (leftClosed P.x0) φm t - rate P E P.Ap P.fp (rightClosed P.x0) φp t
    + (dAp P E φp Qp t * vp t + apF P φp Qp 0 t * dVp P E φp t)
    - (dAm P E φm Qm t * vm t + amF P φm Qm 0 t * dVm P E φm t)
    + (∫ x in Iic (0 : ℝ), deriv (fun s => Hm x s) t)
    + (∫ x in Ioi (0 : ℝ), deriv (fun s => Hp x s) t)
noncomputable def levelDenSlope (P : EquationData) (E : ℝ) (φm φp Qm Qp : ℝ → ℝ → ℝ)
    (t : ℝ) : ℝ :=
  dAp P E φp Qp t - dAm P E φm Qm t
noncomputable def levelSlope (P : EquationData) (E : ℝ) (φm φp Qm Qp Hm Hp : ℝ → ℝ → ℝ)
    (sm sp vm vp : ℝ → ℝ) (t : ℝ) : ℝ :=
  (levelNumSlope P E φm φp Qm Qp Hm Hp sm sp vm vp t * levelDen P φm φp Qm Qp t
      - levelNum P φm φp Qm Qp Hm Hp sm sp vm vp t * levelDenSlope P E φm φp Qm Qp t)
    / (levelDen P φm φp Qm Qp t) ^ 2
noncomputable abbrev physNum (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E : ℝ)
    (t : ℝ) : ℝ :=
  levelNum P φm φp Qm Qp (Hm P E φm Qm) (Hp P E φp Qp)
    (traceS P.Am P.fm P.x0 φm) (traceS P.Ap P.fp P.x0 φp) (Vm P E φm) (Vp P E φp) t
noncomputable abbrev physDen (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  levelDen P φm φp Qm Qp t
noncomputable abbrev physNumSlope (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E : ℝ)
    (t : ℝ) : ℝ :=
  levelNumSlope P E φm φp Qm Qp (Hm P E φm Qm) (Hp P E φp Qp)
    (traceS P.Am P.fm P.x0 φm) (traceS P.Ap P.fp P.x0 φp) (Vm P E φm) (Vp P E φp) t
noncomputable abbrev physDenSlope (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E : ℝ)
    (t : ℝ) : ℝ :=
  levelDenSlope P E φm φp Qm Qp t
noncomputable abbrev physSlope (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E : ℝ)
    (t : ℝ) : ℝ :=
  levelSlope P E φm φp Qm Qp (Hm P E φm Qm) (Hp P E φp Qp)
    (traceS P.Am P.fm P.x0 φm) (traceS P.Ap P.fp P.x0 φp) (Vm P E φm) (Vp P E φp) t
noncomputable abbrev physLevel (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E : ℝ) : ℝ → ℝ :=
  level (amF P φm Qm) (apF P φp Qp) (Hm P E φm Qm) (Hp P E φp Qp)
    (traceS P.Am P.fm P.x0 φm) (traceS P.Ap P.fp P.x0 φp) (Vm P E φm) (Vp P E φp)
set_option maxHeartbeats 2000000 in
theorem physNum_hasDerivAt (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) (t : ℝ) :
    HasDerivAt (physNum P φm φp Qm Qp E) (physNumSlope P φm φp Qm Qp E t) t := by
  have h1 := left_traceS_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t
  have h2 := right_traceS_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t
  have h3 := layerA_right_hasDerivAt_time (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    i q 0 t le_rfl
  have h4 := right_Vp_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t
  have h5 := layerA_left_hasDerivAt_time (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    i q 0 t le_rfl
  have h6 := left_Vm_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t
  have h7 := (r9_physical (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).1 t
  have h8 := (r9_physical (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).2.1 t
  have h := ((((h1.sub h2).add (h3.mul h4)).sub (h5.mul h6)).add h7).add h8
  convert h using 1
  · funext s
    simp only [physNum, levelNum, amF, apF, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  · simp only [physNumSlope, levelNumSlope, dAm, dAp, amF, apF, dVm, dVp]
theorem physDen_hasDerivAt (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) (t : ℝ) :
    HasDerivAt (physDen P φm φp Qm Qp) (physDenSlope P φm φp Qm Qp E t) t := by
  have h3 := layerA_right_hasDerivAt_time (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    i q 0 t le_rfl
  have h5 := layerA_left_hasDerivAt_time (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    i q 0 t le_rfl
  have h := h3.sub h5
  convert h using 1
  · funext s
    simp only [physDen, levelDen, amF, apF, Pi.sub_apply]
  · simp only [physDenSlope, levelDenSlope, dAm, dAp]
set_option maxHeartbeats 2000000 in
theorem physLevel_hasDerivAt (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) (t : ℝ) :
    HasDerivAt (physLevel P φm φp Qm Qp E) (physSlope P φm φp Qm Qp E t) t := by
  obtain ⟨δ, hδ, hgap⟩ := r10_physical (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q
  have hne : physDen P φm φp Qm Qp t ≠ 0 := by
    have h := hgap t
    intro h0
    have hh : layerA P.Ap P.x0 φp Qp 0 t - layerA P.Am P.x0 φm Qm 0 t = 0 := h0
    rw [hh] at h
    linarith
  have h := (physNum_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q t).div
    (physDen_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q t) hne
  convert h using 1
  · funext s
    simp only [physLevel, physNum, physDen, level, levelNum, levelDen, amF, apF,
      Pi.div_apply]
  · simp only [physSlope, levelSlope, physNum, physDen, levelNum, levelDen]
set_option maxHeartbeats 2000000 in
theorem physLevel_deriv_periodic (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    Function.Periodic (fun t => deriv (physLevel P φm φp Qm Qp E) t) P.T := by
  obtain ⟨B, hB, kB, hkB, dec⟩ := physical_source_decay i.h i.hE i.hx i.hum i.hup i.hAm i.sAm
    i.pAm i.hfm i.sfm i.pfm i.hAp i.sAp i.pAp i.hfp i.sfp i.pfp i.tr i.ph
  obtain ⟨δ, hδ, hgap⟩ := r10_physical (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q
  have hn : ∀ t, apF P φp Qp 0 t - amF P φm Qm 0 t ≠ 0 := by
    intro t h0
    have h := hgap t
    have hh : layerA P.Ap P.x0 φp Qp 0 t - layerA P.Am P.x0 φm Qm 0 t = 0 := h0
    rw [hh] at h
    linarith
  obtain ⟨-, hper⟩ := level_regular (T := P.T) (B := B) (k := kB)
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
  exact period_deriv hper
theorem massP_value_abs (H' : ℝ → ℝ → ℝ) {B' k' : ℝ} (hk' : 0 < k')
    (hcont : ContinuousOn (Function.uncurry H') (Ici 0 ×ˢ univ))
    (bd : ∀ t x, 0 ≤ x → |H' x t| ≤ B' * Real.exp (-k' * x)) (t : ℝ) :
    |massP H' t| ≤ B' / k' := by
  have hmeas : AEStronglyMeasurable (fun x => H' x t) (volume.restrict (Ioi (0 : ℝ))) := by
    have hc : ContinuousOn (fun x => H' x t) (Ioi 0) :=
      hcont.comp ((continuousOn_id (s := Ioi (0:ℝ))).prodMk
        (continuousOn_const (s := Ioi (0:ℝ)) (c := t)))
        (fun x hx => ⟨le_of_lt (show (0:ℝ) < x from hx), trivial⟩)
    exact hc.aestronglyMeasurable measurableSet_Ioi
  have hb : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖H' x t‖ ≤ B' * Real.exp (-k' * x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simpa only [Real.norm_eq_abs] using bd t x (le_of_lt (show (0:ℝ) < x from hx))
  have hg : Integrable (fun x => B' * Real.exp (-k' * x)) (volume.restrict (Ioi (0 : ℝ))) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hk') 0).const_mul B'
  calc |massP H' t| ≤ ∫ x in Ioi (0 : ℝ), B' * Real.exp (-k' * x) :=
        norm_integral_le_of_norm_le hg hb
    _ = B' * ∫ x in Ioi (0 : ℝ), Real.exp (-k' * x) := by rw [integral_const_mul]
    _ = B' * (1 / k') := by
        rw [integral_exp_mul_Ioi (a := -k') (by linarith) 0]
        norm_num
    _ = B' / k' := by ring
theorem massM_value_abs (H' : ℝ → ℝ → ℝ) {B' k' : ℝ} (hk' : 0 < k')
    (hcont : ContinuousOn (Function.uncurry H') (Iic 0 ×ˢ univ))
    (bd : ∀ t x, x ≤ 0 → |H' x t| ≤ B' * Real.exp (-k' * |x|)) (t : ℝ) :
    |massM H' t| ≤ B' / k' := by
  have hc : ContinuousOn (fun x => H' x t) (Iic 0) :=
    hcont.comp ((continuousOn_id (s := Iic (0:ℝ))).prodMk
      (continuousOn_const (s := Iic (0:ℝ)) (c := t))) (fun x hx => ⟨hx, trivial⟩)
  have hmeas : AEStronglyMeasurable (fun x => H' x t) (volume.restrict (Iic (0 : ℝ))) :=
    hc.aestronglyMeasurable measurableSet_Iic
  have hb : ∀ᵐ x ∂(volume.restrict (Iic (0 : ℝ))),
      ‖H' x t‖ ≤ B' * Real.exp (k' * x) := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    have h := bd t x (show x ≤ 0 from hx)
    have hexp2 : Real.exp (-k' * |x|) = Real.exp (k' * x) := by
      rw [abs_of_nonpos (show x ≤ 0 from hx)]; ring_nf
    rw [Real.norm_eq_abs, ← hexp2]
    exact h
  have hg : Integrable (fun x => B' * Real.exp (k' * x)) (volume.restrict (Iic (0 : ℝ))) :=
    (integrableOn_exp_mul_Iic hk' 0).const_mul B'
  calc |massM H' t| ≤ ∫ x in Iic (0 : ℝ), B' * Real.exp (k' * x) :=
        norm_integral_le_of_norm_le hg hb
    _ = B' * ∫ x in Iic (0 : ℝ), Real.exp (k' * x) := by rw [integral_const_mul]
    _ = B' * (Real.exp (k' * 0) / k') := by rw [integral_exp_mul_Iic hk' 0]
    _ = B' / k' := by
        rw [mul_zero, Real.exp_zero]
        ring
theorem abs_six_add (a b c d e g : ℝ) :
    |a + b + c + d + e + g| ≤ |a| + |b| + |c| + |d| + |e| + |g| := by
  have h1 := abs_add_le (a + b + c + d + e) g
  have h2 := abs_add_le (a + b + c + d) e
  have h3 := abs_add_le (a + b + c) d
  have h4 := abs_add_le (a + b) c
  have h5 := abs_add_le a b
  linarith
set_option maxHeartbeats 4000000 in
theorem physLevel_deriv_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C > 0, ∀ t, |deriv (physLevel P φm φp Qm Qp E) t| ≤ C := by

  obtain ⟨B, hB, kB, hkB, dec⟩ := physical_source_decay i.h i.hE i.hx i.hum i.hup i.hAm i.sAm
    i.pAm i.hfm i.sfm i.pfm i.hAp i.sAp i.pAp i.hfp i.sfp i.pfp i.tr i.ph
  obtain ⟨K5, hK5, hdir⟩ := layerA_direction_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (E := E) i q
  obtain ⟨Cs, hCs, hrate⟩ := r8_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  obtain ⟨Cv, hCv, hV⟩ := r7_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  obtain ⟨Cm, hCm, km, hkm, hmassbd⟩ :=
    (r9_physical (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).2.2.2.2
  obtain ⟨δ, hδ, hgap⟩ := r10_physical (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q

  have hcontM : ContinuousOn (Function.uncurry (Hm P E φm Qm)) (Iic 0 ×ˢ univ) :=
    (left_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).rhs.cont
  have hcontP : ContinuousOn (Function.uncurry (Hp P E φp Qp)) (Ici 0 ×ˢ univ) :=
    (right_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).rhs.cont

  obtain ⟨BsM, hBsM, bsm⟩ := bounded_phase i.h.geometry.period_pos
    (left_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).cs
    (left_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).ps
  obtain ⟨BsP, hBsP, bsp⟩ := bounded_phase i.h.geometry.period_pos
    (right_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).cs
    (right_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).ps
  obtain ⟨BvM, hBvM, bvm⟩ := bounded_phase i.h.geometry.period_pos
    (left_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).cv
    (left_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).pv
  obtain ⟨BvP, hBvP, bvp⟩ := bounded_phase i.h.geometry.period_pos
    (right_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).cv
    (right_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).pv
  obtain ⟨BaM, hBaM, bam⟩ := bounded_phase i.h.geometry.period_pos
    (left_zero_continuous_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).1
    (left_zero_continuous_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).2
  obtain ⟨BaP, hBaP, bap⟩ := bounded_phase i.h.geometry.period_pos
    (right_zero_continuous_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).1
    (right_zero_continuous_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).2

  have hmassMval : ∀ t, |massM (Hm P E φm Qm) t| ≤ B / kB := fun t =>
    massM_value_abs (Hm P E φm Qm) hkB hcontM
      (fun t x hx => (dec t (fun x => Qm x t) (fun x => Qp x t) (q.L t) (q.R t)).1 x hx) t
  have hmassPval : ∀ t, |massP (Hp P E φp Qp) t| ≤ B / kB := fun t =>
    massP_value_abs (Hp P E φp Qp) hkB hcontP (fun t x hx => by
      have h := (dec t (fun x => Qm x t) (fun x => Qp x t) (q.L t) (q.R t)).2 x hx
      rwa [abs_of_nonneg hx] at h) t

  set Bm : ℝ := B / kB with hBm
  set Bk : ℝ := Cm / km with hBk
  have hmassMval' : ∀ t, |massM (Hm P E φm Qm) t| ≤ Bm := fun t => by
    rw [hBm]; exact hmassMval t
  have hmassPval' : ∀ t, |massP (Hp P E φp Qp) t| ≤ Bm := fun t => by
    rw [hBm]; exact hmassPval t
  have hmassMB : ∀ t, |∫ x in Iic (0 : ℝ), deriv (fun s => Hm P E φm Qm x s) t| ≤ Bk := by
    intro t
    have hder := ((r9_physical (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).1 t).deriv
    rw [hBk, ← hder]
    exact (hmassbd t).1
  have hmassPB : ∀ t, |∫ x in Ioi (0 : ℝ), deriv (fun s => Hp P E φp Qp x s) t| ≤ Bk := by
    intro t
    have hder := ((r9_physical (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).2.1 t).deriv
    rw [hBk, ← hder]
    exact (hmassbd t).2

  have hrm : ∀ t, |rate P E P.Am P.fm (leftClosed P.x0) φm t| ≤ Cs := fun t =>
    (by simpa only [← (left_traceS_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (E := E) i t).deriv] using (hrate t).1)
  have hrp : ∀ t, |rate P E P.Ap P.fp (rightClosed P.x0) φp t| ≤ Cs := fun t =>
    (by simpa only [← (right_traceS_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (E := E) i t).deriv] using (hrate t).2)
  have hdAm : ∀ t, |dAm P E φm Qm t| ≤ K5 := fun t => (hdir t).1 0 le_rfl
  have hdAp : ∀ t, |dAp P E φp Qp t| ≤ K5 := fun t => (hdir t).2 0 le_rfl
  have hdVm : ∀ t, |dVm P E φm t| ≤ Cv := fun t => by
    have heq : dVm P E φm t = deriv (fun s => Vm P E φm s) t :=
      (left_Vm_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t).deriv.symm
    rw [heq]; exact (hV t).1
  have hdVp : ∀ t, |dVp P E φp t| ≤ Cv := fun t => by
    have heq : dVp P E φp t = deriv (fun s => Vp P E φp s) t :=
      (right_Vp_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t).deriv.symm
    rw [heq]; exact (hV t).2

  set Nmax : ℝ := BsM + BsP + BaP * BvP + BaM * BvM + Bm + Bm + 1 with hNmaxdef
  set Npmax : ℝ := Cs + Cs + (K5 * BvP + BaP * Cv) + (K5 * BvM + BaM * Cv)
    + Bk + Bk + 1 with hNpmaxdef
  set Dmax : ℝ := BaP + BaM + 1 with hDmaxdef
  set Dpmax : ℝ := K5 + K5 + 1 with hDpmaxdef
  have hCs0 : 0 ≤ Cs := hCs.le
  have hCv0 : 0 ≤ Cv := hCv.le
  have hK50 : 0 ≤ K5 := hK5
  have hNmax0 : 0 ≤ Nmax := by rw [hNmaxdef]; positivity
  have hNpmax0 : 0 ≤ Npmax := by rw [hNpmaxdef]; positivity
  have hDmax0 : 0 ≤ Dmax := by rw [hDmaxdef]; positivity
  have hDpmax0 : 0 ≤ Dpmax := by rw [hDpmaxdef]; positivity

  have hNumB : ∀ t, |physNum P φm φp Qm Qp E t| ≤ Nmax := by
    intro t
    have hshape : physNum P φm φp Qm Qp E t
        = traceS P.Am P.fm P.x0 φm t + (-(traceS P.Ap P.fp P.x0 φp t))
          + (layerA P.Ap P.x0 φp Qp 0 t * Vp P E φp t)
          + (-(layerA P.Am P.x0 φm Qm 0 t * Vm P E φm t))
          + massM (Hm P E φm Qm) t + massP (Hp P E φp Qp) t := by
      simp only [physNum, levelNum, amF, apF]; ring
    rw [hshape]
    have hsix := abs_six_add (traceS P.Am P.fm P.x0 φm t) (-(traceS P.Ap P.fp P.x0 φp t))
      (layerA P.Ap P.x0 φp Qp 0 t * Vp P E φp t)
      (-(layerA P.Am P.x0 φm Qm 0 t * Vm P E φm t))
      (massM (Hm P E φm Qm) t) (massP (Hp P E φp Qp) t)
    simp only [abs_neg] at hsix
    have h1 : |layerA P.Ap P.x0 φp Qp 0 t * Vp P E φp t| ≤ BaP * BvP := by
      rw [abs_mul]; exact mul_le_mul (bap t) (bvp t) (abs_nonneg _) hBaP
    have h2 : |layerA P.Am P.x0 φm Qm 0 t * Vm P E φm t| ≤ BaM * BvM := by
      rw [abs_mul]; exact mul_le_mul (bam t) (bvm t) (abs_nonneg _) hBaM
    rw [hNmaxdef]
    linarith [hsix, h1, h2, bsm t, bsp t, hmassMval' t, hmassPval' t]
  have hNumSlopeB : ∀ t, |physNumSlope P φm φp Qm Qp E t| ≤ Npmax := by
    intro t
    have hshape : physNumSlope P φm φp Qm Qp E t
        = rate P E P.Am P.fm (leftClosed P.x0) φm t
          + (-(rate P E P.Ap P.fp (rightClosed P.x0) φp t))
          + (dAp P E φp Qp t * Vp P E φp t + layerA P.Ap P.x0 φp Qp 0 t * dVp P E φp t)
          + (-(dAm P E φm Qm t * Vm P E φm t + layerA P.Am P.x0 φm Qm 0 t * dVm P E φm t))
          + (∫ x in Iic (0 : ℝ), deriv (fun s => Hm P E φm Qm x s) t)
          + (∫ x in Ioi (0 : ℝ), deriv (fun s => Hp P E φp Qp x s) t) := by
      simp only [physNumSlope, levelNumSlope, amF, apF, dVm, dVp]; ring
    rw [hshape]
    have hsix := abs_six_add (rate P E P.Am P.fm (leftClosed P.x0) φm t)
      (-(rate P E P.Ap P.fp (rightClosed P.x0) φp t))
      (dAp P E φp Qp t * Vp P E φp t + layerA P.Ap P.x0 φp Qp 0 t * dVp P E φp t)
      (-(dAm P E φm Qm t * Vm P E φm t + layerA P.Am P.x0 φm Qm 0 t * dVm P E φm t))
      (∫ x in Iic (0 : ℝ), deriv (fun s => Hm P E φm Qm x s) t)
      (∫ x in Ioi (0 : ℝ), deriv (fun s => Hp P E φp Qp x s) t)
    simp only [abs_neg] at hsix
    have h1 : |dAp P E φp Qp t * Vp P E φp t + layerA P.Ap P.x0 φp Qp 0 t * dVp P E φp t|
        ≤ K5 * BvP + BaP * Cv := by
      refine (abs_add_le _ _).trans ?_
      have h1a : |dAp P E φp Qp t * Vp P E φp t| ≤ K5 * BvP := by
        rw [abs_mul]; exact mul_le_mul (hdAp t) (bvp t) (abs_nonneg _) hK50
      have h1b : |layerA P.Ap P.x0 φp Qp 0 t * dVp P E φp t| ≤ BaP * Cv := by
        rw [abs_mul]; exact mul_le_mul (bap t) (hdVp t) (abs_nonneg _) hBaP
      linarith
    have h2 : |dAm P E φm Qm t * Vm P E φm t + layerA P.Am P.x0 φm Qm 0 t * dVm P E φm t|
        ≤ K5 * BvM + BaM * Cv := by
      refine (abs_add_le _ _).trans ?_
      have h2a : |dAm P E φm Qm t * Vm P E φm t| ≤ K5 * BvM := by
        rw [abs_mul]; exact mul_le_mul (hdAm t) (bvm t) (abs_nonneg _) hK50
      have h2b : |layerA P.Am P.x0 φm Qm 0 t * dVm P E φm t| ≤ BaM * Cv := by
        rw [abs_mul]; exact mul_le_mul (bam t) (hdVm t) (abs_nonneg _) hBaM
      linarith
    rw [hNpmaxdef]
    linarith [hsix, h1, h2, hrm t, hrp t, hmassMB t, hmassPB t]
  have hDenB : ∀ t, |physDen P φm φp Qm Qp t| ≤ Dmax := by
    intro t
    have hshape : physDen P φm φp Qm Qp t
        = layerA P.Ap P.x0 φp Qp 0 t + (-(layerA P.Am P.x0 φm Qm 0 t)) := by
      simp only [physDen, levelDen, amF, apF]; ring
    rw [hshape]
    have h := abs_add_le (layerA P.Ap P.x0 φp Qp 0 t) (-(layerA P.Am P.x0 φm Qm 0 t))
    simp only [abs_neg] at h
    rw [hDmaxdef]
    linarith [h, bap t, bam t]
  have hDenSlopeB : ∀ t, |physDenSlope P φm φp Qm Qp E t| ≤ Dpmax := by
    intro t
    have hshape : physDenSlope P φm φp Qm Qp E t
        = dAp P E φp Qp t + (-(dAm P E φm Qm t)) := by
      simp only [physDenSlope, levelDenSlope]; ring
    rw [hshape]
    have h := abs_add_le (dAp P E φp Qp t) (-(dAm P E φm Qm t))
    simp only [abs_neg] at h
    rw [hDpmaxdef]
    linarith [h, hdAp t, hdAm t]
  have hDenAbs : ∀ t, δ ≤ |physDen P φm φp Qm Qp t| := by
    intro t
    have h := hgap t
    have hlt : physDen P φm φp Qm Qp t < 0 := by
      rw [show physDen P φm φp Qm Qp t
        = layerA P.Ap P.x0 φp Qp 0 t - layerA P.Am P.x0 φm Qm 0 t from rfl]
      linarith
    rw [abs_of_neg hlt]
    rw [show physDen P φm φp Qm Qp t
      = layerA P.Ap P.x0 φp Qp 0 t - layerA P.Am P.x0 φm Qm 0 t from rfl]
    linarith

  set Ssum : ℝ := Npmax * Dmax + Nmax * Dpmax with hSsum
  have hS0 : 0 ≤ Ssum := by
    rw [hSsum]
    exact add_nonneg (mul_nonneg hNpmax0 hDmax0) (mul_nonneg hNmax0 hDpmax0)
  have hδ2top : 0 < δ ^ 2 := by positivity
  have hSdiv : 0 ≤ Ssum / δ ^ 2 := div_nonneg hS0 hδ2top.le
  refine ⟨Ssum / δ ^ 2 + 1, by linarith, fun t => ?_⟩
  have hderiv := physLevel_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q t
  rw [hderiv.deriv]
  have hDne : physDen P φm φp Qm Qp t ≠ 0 := by
    have h := hDenAbs t
    intro h0
    rw [h0, abs_zero] at h
    linarith
  have hDabs := hDenAbs t
  have hnum : |physNumSlope P φm φp Qm Qp E t * physDen P φm φp Qm Qp t
      - physNum P φm φp Qm Qp E t * physDenSlope P φm φp Qm Qp E t|
      ≤ Ssum := by
    have h1 : |physNumSlope P φm φp Qm Qp E t * physDen P φm φp Qm Qp t|
        ≤ Npmax * Dmax := by
      rw [abs_mul]
      exact mul_le_mul (hNumSlopeB t) (hDenB t) (abs_nonneg _) hNpmax0
    have h2 : |physNum P φm φp Qm Qp E t * physDenSlope P φm φp Qm Qp E t|
        ≤ Nmax * Dpmax := by
      rw [abs_mul]
      exact mul_le_mul (hNumB t) (hDenSlopeB t) (abs_nonneg _) hNmax0
    have h3 : |physNumSlope P φm φp Qm Qp E t * physDen P φm φp Qm Qp t
        - physNum P φm φp Qm Qp E t * physDenSlope P φm φp Qm Qp E t|
        ≤ |physNumSlope P φm φp Qm Qp E t * physDen P φm φp Qm Qp t|
          + |physNum P φm φp Qm Qp E t * physDenSlope P φm φp Qm Qp E t| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le
        (physNumSlope P φm φp Qm Qp E t * physDen P φm φp Qm Qp t)
        (-(physNum P φm φp Qm Qp E t * physDenSlope P φm φp Qm Qp E t))
    linarith
  have hsl : physSlope P φm φp Qm Qp E t
      = (physNumSlope P φm φp Qm Qp E t * physDen P φm φp Qm Qp t
          - physNum P φm φp Qm Qp E t * physDenSlope P φm φp Qm Qp E t)
        / (physDen P φm φp Qm Qp t) ^ 2 := rfl
  rw [hsl, abs_div, abs_pow]
  have hsq : δ ^ 2 ≤ |physDen P φm φp Qm Qp t| ^ 2 := by
    have hδ2' : 0 < δ ^ 2 := by positivity
    nlinarith [hDabs, hδ.le]
  have hstep : |physNumSlope P φm φp Qm Qp E t * physDen P φm φp Qm Qp t
        - physNum P φm φp Qm Qp E t * physDenSlope P φm φp Qm Qp E t|
      / |physDen P φm φp Qm Qp t| ^ 2
      ≤ Ssum / δ ^ 2 := by
    refine (div_le_div_of_nonneg_right hnum (sq_nonneg _)).trans ?_
    exact div_le_div_of_nonneg_left hS0 hδ2top hsq
  linarith [hstep]
end DiplomPhysical.Pullback.ProtoR11
