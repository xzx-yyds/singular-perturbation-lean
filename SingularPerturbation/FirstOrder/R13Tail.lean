import SingularPerturbation.FirstOrder.R9Phys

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
open DiplomPhysical.Pullback.JointCThree
open DiplomPhysical.Pullback.FiniteLayerTime
open DiplomPhysical.Pullback.WeightedSource
open DiplomPhysical.Pullback.ProtoR4Proof
open DiplomPhysical.Pullback.ProtoR6D
open DiplomPhysical.Pullback.ProtoR9
open DiplomPhysical.Pullback.ProtoR9Phys
namespace DiplomPhysical.Pullback.ProtoR13
variable {H : ℝ → ℝ → ℝ} {B B' k k' r : ℝ}
theorem tail_integral_hasDerivAt
    (hcont : ContinuousOn (Function.uncurry H) (Ici r ×ˢ univ))
    (hder : ∀ x t, r ≤ x → HasDerivAt (fun s => H x s) (deriv (fun s => H x s) t) t)
    (bd : ∀ t x, r ≤ x → |H x t| ≤ B * Real.exp (-k * x))
    (bd' : ∀ t x, r ≤ x → |deriv (fun s => H x s) t| ≤ B' * Real.exp (-k' * x))
    (hk : 0 < k) (hk' : 0 < k') (t : ℝ) :
    HasDerivAt (fun t => ∫ x in Ioi r, H x t) (∫ x in Ioi r, deriv (fun s => H x s) t) t := by
  have hmeas : AEStronglyMeasurable (fun x => deriv (fun s => H x s) t)
      (volume.restrict (Ioi r)) :=
    mass_deriv_aestronglyMeasurable (Ioi r) measurableSet_Ioi
      (hcont.mono (fun p hp => ⟨le_of_lt (show r < p.1 from hp.1), hp.2⟩)) (fun x t hx => hder x t (le_of_lt (show r < x from hx))) t
  have hcontOn : ∀ s : ℝ, ContinuousOn (fun x => H x s) (Ioi r) := fun s =>
    hcont.comp ((continuousOn_id (s := Ioi r)).prodMk (continuousOn_const (s := Ioi r) (c := s)))
      (fun x hx => ⟨le_of_lt (show r < x from hx), trivial⟩)
  have hF_meas : ∀ᶠ s : ℝ in 𝓝 t,
      AEStronglyMeasurable (fun x => H x s) (volume.restrict (Ioi r)) := by
    filter_upwards with s
    exact (hcontOn s).aestronglyMeasurable measurableSet_Ioi
  have hF_int : Integrable (fun x => H x t) (volume.restrict (Ioi r)) := by
    have hb : ∀ᵐ x ∂(volume.restrict (Ioi r)),
        ‖H x t‖ ≤ B * Real.exp (-k * x) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      simpa only [Real.norm_eq_abs] using bd t x (le_of_lt (show r < x from hx))
    exact ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hk) r).const_mul B).mono'
      ((hcontOn t).aestronglyMeasurable measurableSet_Ioi) hb
  have hbound_int : Integrable (fun x => B' * Real.exp (-k' * x)) (volume.restrict (Ioi r)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hk') r).const_mul B'
  have hbd : ∀ᵐ a ∂(volume.restrict (Ioi r)), ∀ s ∈ univ,
      ‖deriv (fun u => H a u) s‖ ≤ B' * Real.exp (-k' * a) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    intro s _
    simpa only [Real.norm_eq_abs] using bd' s a (le_of_lt (show r < a from ha))
  have hdiff : ∀ᵐ a ∂(volume.restrict (Ioi r)), ∀ s ∈ univ,
      HasDerivAt (fun z => H a z) (deriv (fun u => H a u) s) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    intro s _
    exact hder a s (le_of_lt (show r < a from ha))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi r)) (F := fun s x => H x s)
    (F' := fun s x => deriv (fun u => H x u) s) (bound := fun x => B' * Real.exp (-k' * x))
    (x₀ := t) (s := univ) univ_mem hF_meas hF_int hmeas hbd hbound_int hdiff).2
theorem tailFlux_hasDerivAt
    (hcont : ContinuousOn (Function.uncurry H) (Ici r ×ˢ univ))
    (hder : ∀ x t, r ≤ x → HasDerivAt (fun s => H x s) (deriv (fun s => H x s) t) t)
    (bd : ∀ t x, r ≤ x → |H x t| ≤ B * Real.exp (-k * x))
    (bd' : ∀ t x, r ≤ x → |deriv (fun s => H x s) t| ≤ B' * Real.exp (-k' * x))
    (hk : 0 < k) (hk' : 0 < k') (t : ℝ) :
    HasDerivAt (fun t => tailFlux (fun y => H y t) r)
      (-(∫ x in Ioi r, deriv (fun s => H x s) t)) t := by
  have h := (tail_integral_hasDerivAt (H := H) hcont hder bd bd' hk hk' t).neg
  convert h using 1
  funext s
  simp only [tailFlux, Pi.neg_apply]
theorem tailFlux_deriv_bound
    (hcont : ContinuousOn (Function.uncurry H) (Ici r ×ˢ univ))
    (hder : ∀ x t, r ≤ x → HasDerivAt (fun s => H x s) (deriv (fun s => H x s) t) t)
    (bd : ∀ t x, r ≤ x → |H x t| ≤ B * Real.exp (-k * x))
    (bd' : ∀ t x, r ≤ x → |deriv (fun s => H x s) t| ≤ B' * Real.exp (-k' * x))
    (hk : 0 < k) (hk' : 0 < k') (t : ℝ) :
    |deriv (fun t => tailFlux (fun y => H y t) r) t| ≤ B' / k' * Real.exp (-k' * r) := by
  rw [(tailFlux_hasDerivAt (H := H) hcont hder bd bd' hk hk' t).deriv, abs_neg]
  have hmeas : AEStronglyMeasurable (fun x => deriv (fun s => H x s) t)
      (volume.restrict (Ioi r)) :=
    mass_deriv_aestronglyMeasurable (Ioi r) measurableSet_Ioi
      (hcont.mono (fun p hp => ⟨le_of_lt (show r < p.1 from hp.1), hp.2⟩)) (fun x t hx => hder x t (le_of_lt (show r < x from hx))) t
  have hb : ∀ᵐ x ∂(volume.restrict (Ioi r)),
      ‖deriv (fun s => H x s) t‖ ≤ B' * Real.exp (-k' * x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simpa only [Real.norm_eq_abs] using bd' t x (le_of_lt (show r < x from hx))
  have hg : Integrable (fun x => B' * Real.exp (-k' * x)) (volume.restrict (Ioi r)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hk') r).const_mul B'
  calc |∫ x in Ioi r, deriv (fun s => H x s) t|
      ≤ ∫ x in Ioi r, B' * Real.exp (-k' * x) := norm_integral_le_of_norm_le hg hb
    _ = B' * ∫ x in Ioi r, Real.exp (-k' * x) := by rw [integral_const_mul]
    _ = B' * (Real.exp (-k' * r) / k') := by
        rw [integral_exp_mul_Ioi (a := -k') (by linarith) r, neg_div_neg_eq]
    _ = B' / k' * Real.exp (-k' * r) := by ring
set_option maxHeartbeats 2000000 in
theorem tailFluxP_hasDerivAt {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    HasDerivAt (fun t => tailFlux (fun y => Hp P E φp Qp y t) r)
      (-(∫ x in Ioi r, deriv (fun s => Hp P E φp Qp x s) t)) t := by
  obtain ⟨B, hB, kB, hkB, dec⟩ := physical_source_decay i.h i.hE i.hx i.hum i.hup i.hAm i.sAm
    i.pAm i.hfm i.sfm i.pfm i.hAp i.sAp i.pAp i.hfp i.sfp i.pfp i.tr i.ph
  obtain ⟨C, hC, kD, hkD, hbd⟩ :=
    H_deriv_exp_of_r4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q
      (r4_proved P φm φp Qm Qp p₀ E)
  have hcont : ContinuousOn (Function.uncurry (Hp P E φp Qp)) (Ici r ×ˢ univ) :=
    (right_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).rhs.cont.mono
      (fun p hp => ⟨hr.trans hp.1, hp.2⟩)
  have hder : ∀ x t, r ≤ x →
      HasDerivAt (fun s => Hp P E φp Qp x s) (deriv (fun s => Hp P E φp Qp x s) t) t := by
    intro x t hx
    have h := Hp_hasDerivAt_of_r4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      i q (r4_proved P φm φp Qm Qp p₀ E) x t (hr.trans hx)
    simpa only [h.deriv] using h
  have bd : ∀ t x, r ≤ x → |Hp P E φp Qp x t| ≤ B * Real.exp (-kB * x) := by
    intro t x hx
    have h := (dec t (fun x => Qm x t) (fun x => Qp x t) (q.L t) (q.R t)).2 x (hr.trans hx)
    rwa [abs_of_nonneg (hr.trans hx)] at h
  have bd' : ∀ t x, r ≤ x →
      |deriv (fun s => Hp P E φp Qp x s) t| ≤ C * Real.exp (-kD * x) := by
    intro t x hx
    have h := (hbd t).2 x (hr.trans hx)
    rwa [abs_of_nonneg (hr.trans hx)] at h
  exact tailFlux_hasDerivAt (H := Hp P E φp Qp) hcont hder bd bd' hkB hkD t
set_option maxHeartbeats 2000000 in
theorem tailFluxP_deriv_bound {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ}
    {E : ℝ} (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C' > 0, ∃ k' > 0, ∀ r : ℝ, 0 ≤ r → ∀ t,
      |deriv (fun t => tailFlux (fun y => Hp P E φp Qp y t) r) t|
        ≤ C' / k' * Real.exp (-k' * r) := by
  obtain ⟨B, hB, kB, hkB, dec⟩ := physical_source_decay i.h i.hE i.hx i.hum i.hup i.hAm i.sAm
    i.pAm i.hfm i.sfm i.pfm i.hAp i.sAp i.pAp i.hfp i.sfp i.pfp i.tr i.ph
  obtain ⟨C, hC, kD, hkD, hbd⟩ :=
    H_deriv_exp_of_r4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q
      (r4_proved P φm φp Qm Qp p₀ E)
  refine ⟨C, hC, kD, hkD, fun r hr t => ?_⟩
  have hcont : ContinuousOn (Function.uncurry (Hp P E φp Qp)) (Ici r ×ˢ univ) :=
    (right_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).rhs.cont.mono
      (fun p hp => ⟨hr.trans hp.1, hp.2⟩)
  have hder : ∀ x t, r ≤ x →
      HasDerivAt (fun s => Hp P E φp Qp x s) (deriv (fun s => Hp P E φp Qp x s) t) t := by
    intro x t hx
    have h := Hp_hasDerivAt_of_r4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      i q (r4_proved P φm φp Qm Qp p₀ E) x t (hr.trans hx)
    simpa only [h.deriv] using h
  have bd : ∀ t x, r ≤ x → |Hp P E φp Qp x t| ≤ B * Real.exp (-kB * x) := by
    intro t x hx
    have h := (dec t (fun x => Qm x t) (fun x => Qp x t) (q.L t) (q.R t)).2 x (hr.trans hx)
    rwa [abs_of_nonneg (hr.trans hx)] at h
  have bd' : ∀ t x, r ≤ x →
      |deriv (fun s => Hp P E φp Qp x s) t| ≤ C * Real.exp (-kD * x) := by
    intro t x hx
    have h := (hbd t).2 x (hr.trans hx)
    rwa [abs_of_nonneg (hr.trans hx)] at h
  exact tailFlux_deriv_bound (H := Hp P E φp Qp) hcont hder bd bd' hkB hkD t
set_option maxHeartbeats 2000000 in
theorem tailFluxM_hasDerivAt {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ}
    {E : ℝ} (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) {r : ℝ} (hr : 0 ≤ r)
    (t : ℝ) :
    HasDerivAt (fun t => tailFlux (fun y => Hm P E φm Qm (-y) t) r)
      (-(∫ x in Ioi r, deriv (fun s => Hm P E φm Qm (-x) s) t)) t := by
  obtain ⟨B, hB, kB, hkB, dec⟩ := physical_source_decay i.h i.hE i.hx i.hum i.hup i.hAm i.sAm
    i.pAm i.hfm i.sfm i.pfm i.hAp i.sAp i.pAp i.hfp i.sfp i.pfp i.tr i.ph
  obtain ⟨C, hC, kD, hkD, hbd⟩ :=
    H_deriv_exp_of_r4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q
      (r4_proved P φm φp Qm Qp p₀ E)
  have hcontM : ContinuousOn (Function.uncurry (Hm P E φm Qm)) (Iic 0 ×ˢ univ) :=
    (left_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).rhs.cont
  have hcont : ContinuousOn (Function.uncurry (fun y s => Hm P E φm Qm (-y) s))
      (Ici r ×ˢ univ) := by
    refine hcontM.comp (f := fun p : ℝ × ℝ => (-p.1, p.2))
      ((continuous_fst.neg).prodMk continuous_snd).continuousOn ?_
    intro p hp
    have h1 : r ≤ p.1 := hp.1
    exact ⟨show -p.1 ≤ 0 by linarith, hp.2⟩
  have hder : ∀ y t, r ≤ y →
      HasDerivAt (fun s => Hm P E φm Qm (-y) s) (deriv (fun s => Hm P E φm Qm (-y) s) t) t := by
    intro y t hy
    have h := Hm_hasDerivAt_of_r4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      i q (r4_proved P φm φp Qm Qp p₀ E) (-y) t (by linarith)
    simpa only [h.deriv] using h
  have bd : ∀ t y, r ≤ y → |Hm P E φm Qm (-y) t| ≤ B * Real.exp (-kB * y) := by
    intro t y hy
    have h := (dec t (fun x => Qm x t) (fun x => Qp x t) (q.L t) (q.R t)).1 (-y) (by linarith)
    rwa [abs_of_nonpos (by linarith : -y ≤ 0), neg_neg] at h
  have bd' : ∀ t y, r ≤ y →
      |deriv (fun s => Hm P E φm Qm (-y) s) t| ≤ C * Real.exp (-kD * y) := by
    intro t y hy
    have h := (hbd t).1 (-y) (by linarith)
    rwa [abs_of_nonpos (by linarith : -y ≤ 0), neg_neg] at h
  exact tailFlux_hasDerivAt (H := fun y s => Hm P E φm Qm (-y) s) hcont hder bd bd' hkB hkD t
set_option maxHeartbeats 2000000 in
theorem tailFluxM_deriv_bound {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ}
    {E : ℝ} (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C' > 0, ∃ k' > 0, ∀ r : ℝ, 0 ≤ r → ∀ t,
      |deriv (fun t => tailFlux (fun y => Hm P E φm Qm (-y) t) r) t|
        ≤ C' / k' * Real.exp (-k' * r) := by
  obtain ⟨B, hB, kB, hkB, dec⟩ := physical_source_decay i.h i.hE i.hx i.hum i.hup i.hAm i.sAm
    i.pAm i.hfm i.sfm i.pfm i.hAp i.sAp i.pAp i.hfp i.sfp i.pfp i.tr i.ph
  obtain ⟨C, hC, kD, hkD, hbd⟩ :=
    H_deriv_exp_of_r4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q
      (r4_proved P φm φp Qm Qp p₀ E)
  refine ⟨C, hC, kD, hkD, fun r hr t => ?_⟩
  have hcontM : ContinuousOn (Function.uncurry (Hm P E φm Qm)) (Iic 0 ×ˢ univ) :=
    (left_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).rhs.cont
  have hcont : ContinuousOn (Function.uncurry (fun y s => Hm P E φm Qm (-y) s))
      (Ici r ×ˢ univ) := by
    refine hcontM.comp (f := fun p : ℝ × ℝ => (-p.1, p.2))
      ((continuous_fst.neg).prodMk continuous_snd).continuousOn ?_
    intro p hp
    have h1 : r ≤ p.1 := hp.1
    exact ⟨show -p.1 ≤ 0 by linarith, hp.2⟩
  have hder : ∀ y t, r ≤ y →
      HasDerivAt (fun s => Hm P E φm Qm (-y) s) (deriv (fun s => Hm P E φm Qm (-y) s) t) t := by
    intro y t hy
    have h := Hm_hasDerivAt_of_r4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      i q (r4_proved P φm φp Qm Qp p₀ E) (-y) t (by linarith)
    simpa only [h.deriv] using h
  have bd : ∀ t y, r ≤ y → |Hm P E φm Qm (-y) t| ≤ B * Real.exp (-kB * y) := by
    intro t y hy
    have h := (dec t (fun x => Qm x t) (fun x => Qp x t) (q.L t) (q.R t)).1 (-y) (by linarith)
    rwa [abs_of_nonpos (by linarith : -y ≤ 0), neg_neg] at h
  have bd' : ∀ t y, r ≤ y →
      |deriv (fun s => Hm P E φm Qm (-y) s) t| ≤ C * Real.exp (-kD * y) := by
    intro t y hy
    have h := (hbd t).1 (-y) (by linarith)
    rwa [abs_of_nonpos (by linarith : -y ≤ 0), neg_neg] at h
  exact tailFlux_deriv_bound (H := fun y s => Hm P E φm Qm (-y) s) hcont hder bd bd' hkB hkD t
theorem tailFluxM_deriv_bound_xi {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ}
    {E : ℝ} (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C' > 0, ∃ k' > 0, ∀ ξ : ℝ, ξ ≤ 0 → ∀ t,
      |deriv (fun t => tailFlux (fun y => Hm P E φm Qm (-y) t) (-ξ)) t|
        ≤ C' / k' * Real.exp (-k' * |ξ|) := by
  obtain ⟨C', hC', k', hk', hb⟩ := tailFluxM_deriv_bound (P := P) (φm := φm) (φp := φp)
    (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E) i q
  refine ⟨C', hC', k', hk', fun ξ hξ t => ?_⟩
  have h := hb (-ξ) (by linarith) t
  rw [abs_of_nonpos hξ]
  exact h
end DiplomPhysical.Pullback.ProtoR13
