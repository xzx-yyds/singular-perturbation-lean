/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.Analysis.ParameterIntegral

/-! Parameter derivatives of half-line Bochner integrals. The parameter order and the
spatial order are independent. -/

open Set Filter MeasureTheory
open scoped Topology Interval Nat

namespace SingularPerturbation.HalfLine

noncomputable def polyExp (κ : ℝ) (q : ℕ) (x : ℝ) : ℝ :=
  (1 + x)^q * Real.exp (-κ*x)

noncomputable def absorbConst (κ : ℝ) (q : ℕ) : ℝ :=
  (q.factorial : ℝ) / (κ/2)^q * Real.exp (κ/2)

theorem absorbConst_pos {κ : ℝ} (hκ : 0 < κ) (q : ℕ) :
    0 < absorbConst κ q := by
  unfold absorbConst
  exact mul_pos (div_pos (by exact_mod_cast Nat.factorial_pos q) (pow_pos (half_pos hκ) q))
    (Real.exp_pos _)

theorem polyExp_absorb {κ x : ℝ} (hκ : 0 < κ) (hx : 0 ≤ x) (q : ℕ) :
    polyExp κ q x ≤ absorbConst κ q * Real.exp (-(κ/2)*x) := by
  have hp : 0 < (κ/2)^q := pow_pos (half_pos hκ) q
  have hf : 0 < (q.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos q
  have h := Real.pow_div_factorial_le_exp ((κ/2)*(1+x)) (by positivity) q
  rw [mul_pow, div_le_iff₀ hf] at h
  have he : (1+x)^q ≤ (q.factorial : ℝ) / (κ/2)^q * Real.exp ((κ/2)*(1+x)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hp]
    simpa only [mul_comm] using h
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans_eq ?_
  unfold absorbConst
  rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem integrableOn_polyExp {κ : ℝ} (hκ : 0 < κ) (q : ℕ) :
    IntegrableOn (polyExp κ q) (Ici (0 : ℝ)) := by
  have he : IntegrableOn (fun x : ℝ => Real.exp (-(κ/2)*x)) (Ici (0 : ℝ)) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hκ)) 0)
  have hc : Continuous (polyExp κ q) := by unfold polyExp; fun_prop
  apply (he.const_mul (absorbConst κ q)).mono' hc.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ polyExp κ q x by
    unfold polyExp; exact mul_nonneg (pow_nonneg (by linarith [mem_Ici.mp hx]) _) (Real.exp_pos _).le)]
  exact polyExp_absorb hκ hx q

theorem polyExp_tail {κ x : ℝ} (hκ : 0 < κ) (hx : 0 ≤ x) (q : ℕ) :
    (∫ z in Ici x, polyExp κ q z) ≤
      (∫ z in Ici (0 : ℝ), polyExp κ q z) * polyExp κ q x := by
  have hmap : MeasurePreserving (fun z : ℝ => z + x) (volume.restrict (Ici 0))
      (volume.restrict (Ici x)) := by
    have H := (measurePreserving_add_right volume x).restrict_preimage (measurableSet_Ici (a := x))
    have he : (fun z : ℝ => z + x) ⁻¹' Ici x = Ici 0 := by ext z; simp
    rwa [he] at H
  rw [← hmap.integral_comp (MeasurableEquiv.addRight x).measurableEmbedding (polyExp κ q)]
  rw [← integral_mul_const]
  have hi := (integrableOn_polyExp hκ q).mono_set (Ici_subset_Ici.mpr hx)
  exact setIntegral_mono_on (hmap.integrable_comp_of_integrable hi)
    ((integrableOn_polyExp hκ q).mul_const _) measurableSet_Ici (by
  · intro z hz
    have hz' : 0 ≤ z := hz
    have hh : (1 + (z+x))^q ≤ ((1+z)*(1+x))^q := by
      apply pow_le_pow_left₀ (by linarith) _ _
      nlinarith only [mul_nonneg hz' hx]
    unfold polyExp
    rw [show -κ*(z+x) = -κ*z + -κ*x by ring, Real.exp_add]
    rw [mul_pow] at hh
    calc
      _ ≤ ((1+z)^q*(1+x)^q) * (Real.exp (-κ*z)*Real.exp (-κ*x)) :=
        mul_le_mul_of_nonneg_right hh (by positivity)
      _ = _ := by ring)

section Param
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

noncomputable def pjet (k : ℕ) (U : Set E) (g : ℝ × E → G) (p : ℝ × E) :
    E [×k]→L[ℝ] G := iteratedFDerivWithin ℝ k (fun w => g (p.1,w)) U p.2

/-- Spatial continuity of the parameter jets, without demanding any spatial derivative. -/
def ParamSmooth (r : ℕ) (S : Set ℝ) (U : Set E) (g : ℝ × E → G) : Prop :=
  (∀ z ∈ S, ContDiffOn ℝ r (fun w => g (z,w)) U) ∧
  ∀ k ≤ r, ContinuousOn (pjet k U g) (S ×ˢ U)

omit [NormedSpace ℝ E] [NormedSpace ℝ G] in
private theorem slice_spatial {S : Set ℝ} {U : Set E} {g : ℝ × E → G}
    (hg : ContinuousOn g (S ×ˢ U)) {w : E} (hw : w ∈ U) :
    ContinuousOn (fun z => g (z,w)) S :=
  hg.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hz => ⟨hz,hw⟩)

omit [NormedSpace ℝ E] [NormedSpace ℝ G] in
private theorem slice_param {S : Set ℝ} {U : Set E} {g : ℝ × E → G}
    (hg : ContinuousOn g (S ×ˢ U)) {z : ℝ} (hz : z ∈ S) :
    ContinuousOn (fun w => g (z,w)) U :=
  hg.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hw => ⟨hz,hw⟩)

theorem ParamSmooth.continuousOn {r : ℕ} {S : Set ℝ} {U : Set E} {g : ℝ × E → G}
    (h : ParamSmooth r S U g) : ContinuousOn g (S ×ˢ U) := by
  let L := continuousMultilinearCurryFin0 ℝ E G
  exact L.continuous.comp_continuousOn (h.2 0 (Nat.zero_le r))

variable [CompleteSpace G]

/-- DCT on a fixed measure, with a possibly different integrable bound on each local
parameter neighborhood and at each order. At step `k+1`, the only differentiated
integrand is the `k`-th jet. -/
theorem integral_paramJets (r : ℕ) {μ : Measure ℝ} {S : Set ℝ} {U : Set E}
    {g : ℝ × E → G} (hU : IsOpen U) (hS : ∀ᵐ z ∂μ, z ∈ S)
    (hreg : ∀ z ∈ S, ContDiffOn ℝ r (fun w => g (z,w)) U)
    (hmeas : ∀ k ≤ r, ∀ w ∈ U, AEStronglyMeasurable (fun z => pjet k U g (z,w)) μ)
    (hdom : ∀ k ≤ r, ∀ w ∈ U, ∃ V ∈ 𝓝 w, ∃ B : ℝ → ℝ, Integrable B μ ∧
      ∀ᵐ z ∂μ, ∀ v ∈ V, ‖pjet k U g (z,v)‖ ≤ B z) :
    ContDiffOn ℝ r (fun w => ∫ z, g (z,w) ∂μ) U ∧
      ∀ k ≤ r, ∀ w ∈ U, iteratedFDerivWithin ℝ k (fun v => ∫ z, g (z,v) ∂μ) U w =
        ∫ z, pjet k U g (z,w) ∂μ := by
  let J := fun k (w : E) => ∫ z, pjet k U g (z,w) ∂μ
  let f := fun w : E => ∫ z, g (z,w) ∂μ
  have hi k (hk : k ≤ r) w (hw : w ∈ U) : Integrable (fun z => pjet k U g (z,w)) μ := by
    obtain ⟨V,hV,B,hB,h⟩ := hdom k hk w hw
    exact hB.mono' (hmeas k hk w hw) (h.mono fun _ hz => hz _ (mem_of_mem_nhds hV))
  have hc k (hk : k ≤ r) : ContinuousOn (J k) U := by
    intro w hw
    obtain ⟨V,hV,B,hB,h⟩ := hdom k hk w hw
    apply continuousWithinAt_of_dominated (bound := B)
    · filter_upwards [self_mem_nhdsWithin (s := U) (a := w)] with v hv
      exact hmeas k hk v hv
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (t := U) hV] with v hv
      exact h.mono (fun _ hz => hz v hv)
    · exact hB
    · filter_upwards [hS] with z hz
      exact (hreg z hz).continuousOn_iteratedFDerivWithin (by exact_mod_cast hk) hU.uniqueDiffOn w hw
  have hd k (hk : k+1 ≤ r) w (hw : w ∈ U) :
      HasFDerivAt (J k) ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => E) G)
        (J (k+1) w)) w := by
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => E) G)
    obtain ⟨V,hV,B,hB,h⟩ := hdom (k+1) hk w hw
    let Q : (E [×(k+1)]→L[ℝ] G) →L[ℝ] (E →L[ℝ] (E [×k]→L[ℝ] G)) :=
      L.toContinuousLinearEquiv.toContinuousLinearMap
    change HasFDerivAt (J k) (Q (∫ z, pjet (k+1) U g (z,w) ∂μ)) w
    rw [← Q.integral_comp_comm (𝕜 := ℝ) (Fₗ := E →L[ℝ] (E [×k]→L[ℝ] G)) (hi _ hk _ hw)]
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (s := V ∩ U) (bound := B)
      (F := fun v z => pjet k U g (z,v)) (F' := fun v z => Q (pjet (k+1) U g (z,v)))
    · exact inter_mem hV (hU.mem_nhds hw)
    · filter_upwards [hU.mem_nhds hw] with v hv
      exact hmeas k (by omega) v hv
    · exact hi k (by omega) w hw
    · exact Q.continuous.comp_aestronglyMeasurable (hmeas (k+1) hk w hw)
    · exact h.mono (fun z hz v hv => by
        change ‖L (pjet (k+1) U g (z,v))‖ ≤ B z
        rw [L.norm_map]
        exact hz v hv.1)
    · exact hB
    · filter_upwards [hS] with z hz v hv
      have hh := ((hreg z hz).differentiableOn_iteratedFDerivWithin
        (m := k) (by exact_mod_cast (show k < r by omega)) hU.uniqueDiffOn v hv.2).hasFDerivWithinAt
      rw [fderivWithin_iteratedFDerivWithin] at hh
      exact hh.hasFDerivAt (hU.mem_nhds hv.2)
  have he k (hk : k ≤ r) : EqOn (iteratedFDerivWithin ℝ k f U) (J k) U := by
    induction k with
    | zero =>
      intro w hw
      let L := (continuousMultilinearCurryFin0 ℝ E G).toContinuousLinearEquiv.toContinuousLinearMap
      apply (continuousMultilinearCurryFin0 ℝ E G).injective
      change _ = L (J 0 w)
      rw [← L.integral_comp_comm (𝕜 := ℝ) (Fₗ := G) (hi 0 hk w hw)]
      simp only [pjet, f, iteratedFDerivWithin_zero_eq_comp, Function.comp_apply, L,
        ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        LinearIsometryEquiv.apply_symm_apply]
    | succ k ih =>
      intro w hw
      rw [iteratedFDerivWithin_succ_eq_comp_left, Function.comp_apply,
        fderivWithin_congr (ih (by omega)) (ih (by omega) hw),
        (hd k hk w hw).hasFDerivWithinAt.fderivWithin (hU.uniqueDiffOn w hw),
        LinearIsometryEquiv.symm_apply_apply]
  refine ⟨(contDiffOn_iff_continuousOn_differentiableOn hU.uniqueDiffOn).2 ⟨?_,?_⟩, he⟩
  · intro k hk
    have hk' : k ≤ r := by exact_mod_cast hk
    exact (hc k hk').congr (he k hk')
  · intro k hk
    have hk' : k + 1 ≤ r := by exact_mod_cast hk
    have H : DifferentiableOn ℝ (J k) U := fun w hw =>
      (hd k hk' w hw).differentiableAt.differentiableWithinAt
    exact H.congr (he k (by omega))

end Param

section HalfLine
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

noncomputable def outwardFlux (H : ℝ × E → G) (p : ℝ × E) : G :=
  -(∫ z in Ici p.1, H (z,p.2))

/-- The order-dependent amplitudes and powers share one positive rate. -/
def PolyTail (r : ℕ) (U : Set E) (g : ℝ × E → G) (C : ℕ → ℝ) (q : ℕ → ℕ) (κ : ℝ) : Prop :=
  ∀ k ≤ r, ∀ z ≥ 0, ∀ w ∈ U, ‖pjet k U g (z,w)‖ ≤ C k * polyExp κ (q k) z

private theorem norm_integral_polyExp {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} {κ C x : ℝ} {q : ℕ} (hκ : 0 < κ) (hC : 0 ≤ C) (hx : 0 ≤ x)
    (hb : ∀ z ≥ x, ‖f z‖ ≤ C * polyExp κ q z) :
    ‖∫ z in Ici x, f z‖ ≤ (C * ∫ z in Ici (0 : ℝ), polyExp κ q z) * polyExp κ q x := by
  have hi := ((integrableOn_polyExp hκ q).mono_set (Ici_subset_Ici.mpr hx)).const_mul C
  have h := norm_integral_le_of_norm_le hi (f := f) (by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with z hz
    exact hb z hz)
  rw [integral_const_mul] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (polyExp_tail hκ hx q) hC).trans_eq (by ring))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace G] in
private theorem flux_split {H : ℝ × E → G} {x : ℝ} {w : E} (hx : 0 ≤ x)
    (hi : IntegrableOn (fun z => H (z,w)) (Ici (0 : ℝ))) :
    outwardFlux H (x,w) = SingularPerturbation.Parametric.upperIntegral H (x,w) + outwardFlux H (0,w) := by
  have hs := intervalIntegral.integral_interval_add_Ioi
    ((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mp hi)
    ((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mp (hi.mono_set (Ici_subset_Ici.mpr hx)))
  unfold outwardFlux SingularPerturbation.Parametric.upperIntegral
  simp only [integral_Ici_eq_integral_Ioi]
  rw [← hs]
  abel

omit [NormedSpace ℝ E] [CompleteSpace G] in
theorem continuousOn_primitive {U : Set E} {g : ℝ × E → G}
    (hg : ContinuousOn g (Ici 0 ×ˢ U)) :
    ContinuousOn (SingularPerturbation.Parametric.upperIntegral g) (Ici 0 ×ˢ U) := by
  intro p hp
  let R : ℝ := p.1 + 1
  have hpR : p ∈ Icc 0 R ×ˢ U := ⟨⟨hp.1, by dsimp [R]; linarith⟩,hp.2⟩
  have he : Icc 0 R ×ˢ U =ᶠ[𝓝 p] Ici 0 ×ˢ U := by
    have H : ∀ᶠ y : ℝ × E in 𝓝 p, y.1 < R :=
      continuous_fst.continuousAt.eventually_lt continuousAt_const (by dsimp [R]; linarith)
    filter_upwards [H] with y hy
    exact propext ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hy.le⟩,h.2⟩⟩
  rw [ContinuousWithinAt, ← nhdsWithin_eq_iff_eventuallyEqSet.mpr he]
  exact SingularPerturbation.Parametric.continuousOn_upperIntegral (hg.mono (prod_mono_left Icc_subset_Ici_self)) p hpR

/-- Local integrable envelopes suffice for all parameter derivatives of the flux.
The zeroth spatial slice is continuous for the endpoint theorem. -/
theorem outwardFlux_local (r : ℕ) {U : Set E} {H : ℝ × E → G}
    (hU : IsOpen U) (hH : ParamSmooth r (Ici 0) U H)
    (hdom : ∀ k ≤ r, ∀ w ∈ U, ∃ V ∈ 𝓝 w, ∃ B : ℝ → ℝ, IntegrableOn B (Ici 0) ∧
      ∀ z ≥ 0, ∀ v ∈ V, ‖pjet k U H (z,v)‖ ≤ B z) :
    ParamSmooth r (Ici 0) U (outwardFlux H) ∧
    (∀ k ≤ r, ∀ x ≥ 0, ∀ w ∈ U,
      pjet k U (outwardFlux H) (x,w) = -(∫ z in Ici x, pjet k U H (z,w))) ∧
    ∀ x ≥ 0, ∀ w ∈ U,
      HasDerivWithinAt (fun y => outwardFlux H (y,w)) (H (x,w)) (Ici 0) x := by
  have hm k (hk : k ≤ r) {x : ℝ} (hx : 0 ≤ x) w (hw : w ∈ U) :
      AEStronglyMeasurable (fun z => pjet k U H (z,w)) (volume.restrict (Ici x)) :=
    ((slice_spatial (hH.2 k hk) hw).mono (Ici_subset_Ici.mpr hx)).aestronglyMeasurable measurableSet_Ici
  have hi k (hk : k ≤ r) w (hw : w ∈ U) : IntegrableOn (fun z => pjet k U H (z,w)) (Ici 0) := by
    obtain ⟨V,hV,B,hB,h⟩ := hdom k hk w hw
    apply hB.mono' (hm k hk le_rfl w hw)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with z hz
    exact h z hz w (mem_of_mem_nhds hV)
  have int {x : ℝ} (hx : 0 ≤ x) := integral_paramJets r (μ := volume.restrict (Ici x))
    hU ((ae_restrict_mem (μ := volume) measurableSet_Ici).mono (fun z hz => hx.trans (mem_Ici.mp hz)))
    hH.1 (fun k hk => hm k hk hx) (fun k hk w hw => by
      obtain ⟨V,hV,B,hB,h⟩ := hdom k hk w hw
      refine ⟨V,hV,B,hB.mono_set (Ici_subset_Ici.mpr hx),?_⟩
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with z hz
      exact h z (hx.trans hz))
  have eq k (hk : k ≤ r) x (hx : 0 ≤ x) w (hw : w ∈ U) :
      pjet k U (outwardFlux H) (x,w) = -(∫ z in Ici x, pjet k U H (z,w)) := by
    change iteratedFDerivWithin ℝ k (-(fun v => ∫ z in Ici x, H (z,v))) U w = _
    rw [iteratedFDerivWithin_neg_apply (𝕜 := ℝ) hU.uniqueDiffOn hw, (int hx).2 k hk w hw]
  have hc k (hk : k ≤ r) : ContinuousOn (fun w => -(∫ z in Ici (0 : ℝ), pjet k U H (z,w))) U :=
    ((int le_rfl).1.continuousOn_iteratedFDerivWithin (by exact_mod_cast hk) hU.uniqueDiffOn).neg.congr
      (fun w hw => congrArg Neg.neg ((int le_rfl).2 k hk w hw).symm)
  refine ⟨⟨fun x hx => (int hx).1.neg, ?_⟩,eq,?_⟩
  · intro k hk
    refine ((continuousOn_primitive (hH.2 k hk)).add
      ((hc k hk).comp continuous_snd.continuousOn (fun {_} hp => hp.2 : MapsTo Prod.snd (Ici (0 : ℝ) ×ˢ U) U))).congr ?_
    intro p hp
    exact (eq k hk p.1 hp.1 p.2 hp.2).trans (flux_split hp.1 (hi k hk p.2 hp.2))
  · intro x hx w hw
    have hiH : IntegrableOn (fun z => H (z,w)) (Ici 0) := by
      let Q := (continuousMultilinearCurryFin0 ℝ E G).toContinuousLinearEquiv.toContinuousLinearMap
      exact Q.integrable_comp (hi 0 (Nat.zero_le r) w hw)
    let R : ℝ := x+1
    have hxR : x ∈ Icc 0 R := ⟨hx,by dsimp [R]; linarith⟩
    have he : Icc 0 R =ᶠ[𝓝 x] Ici 0 := by
      filter_upwards [gt_mem_nhds (show x < R by dsimp [R]; linarith)] with y hy
      exact propext ⟨fun h => h.1,fun h => ⟨h,hy.le⟩⟩
    have ha := (SingularPerturbation.Parametric.hasDerivWithinAt_upperIntegral
      (hH.continuousOn.mono (prod_mono_left Icc_subset_Ici_self)) hw hxR).add_const (outwardFlux H (0,w))
    have h := ha.congr (fun y hy => flux_split (Icc_subset_Ici_self hy) hiH) (flux_split hx hiH)
    simpa only [HasDerivWithinAt, HasFDerivWithinAt, nhdsWithin_eq_iff_eventuallyEqSet.mpr he] using h

/-- Global polynomial-exponential bounds retain their power and rate after taking the tail. -/
theorem outwardFlux_paramReg (r : ℕ) {U : Set E} {H : ℝ × E → G}
    {C : ℕ → ℝ} {q : ℕ → ℕ} {κ : ℝ} (hU : IsOpen U) (hH : ParamSmooth r (Ici 0) U H)
    (hκ : 0 < κ) (hC : ∀ k ≤ r, 0 ≤ C k) (ht : PolyTail r U H C q κ) :
    ParamSmooth r (Ici 0) U (outwardFlux H) ∧
    (∀ k ≤ r, ∀ x ≥ 0, ∀ w ∈ U,
      pjet k U (outwardFlux H) (x,w) = -(∫ z in Ici x, pjet k U H (z,w))) ∧
    PolyTail r U (outwardFlux H) (fun k => C k * ∫ z in Ici (0 : ℝ), polyExp κ (q k) z) q κ ∧
    ∀ x ≥ 0, ∀ w ∈ U,
      HasDerivWithinAt (fun y => outwardFlux H (y,w)) (H (x,w)) (Ici 0) x := by
  obtain ⟨hs,he,hd⟩ := outwardFlux_local r hU hH (fun k hk w hw =>
    ⟨U,hU.mem_nhds hw,fun z => C k * polyExp κ (q k) z,
      (integrableOn_polyExp hκ (q k)).const_mul _, fun z hz v hv => ht k hk z hz v hv⟩)
  refine ⟨hs,he,?_,hd⟩
  intro k hk x hx w hw
  rw [he k hk x hx w hw, norm_neg]
  exact norm_integral_polyExp hκ (hC k hk) hx (fun z hz => ht k hk z (hx.trans hz) w hw)

end HalfLine


/-- A closed elementary constant for the polynomial-exponential tail. -/
theorem polyExp_tail_explicit {κ x : ℝ} (hκ : 0 < κ) (hx : 0 ≤ x) (q : ℕ) :
    (∫ z in Ici x, polyExp κ q z) ≤ (absorbConst κ q / (κ/2)) * polyExp κ q x := by
  have he : IntegrableOn (fun z : ℝ => absorbConst κ q * Real.exp (-(κ/2)*z)) (Ici (0 : ℝ)) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hκ)) 0).const_mul _)
  have h := setIntegral_mono_on (integrableOn_polyExp hκ q) he measurableSet_Ici
    (fun z hz => polyExp_absorb hκ hz q)
  rw [integral_const_mul, integral_Ici_eq_integral_Ioi (f := fun z => Real.exp (-(κ/2)*z)),
    integral_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hκ))] at h
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, mul_one_div] at h
  exact (polyExp_tail hκ hx q).trans (mul_le_mul_of_nonneg_right h (by
    unfold polyExp; exact mul_nonneg (pow_nonneg (by linarith) _) (Real.exp_pos _).le))

section Compact
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- Compact-local polynomial-exponential domination, with no global uniformity imposed. -/
theorem outwardFlux_of_compactBounds (r : ℕ) {U : Set E} {H : ℝ × E → G}
    (hU : IsOpen U) (hH : ParamSmooth r (Ici 0) U H)
    (hK : ∀ K ⊆ U, IsCompact K → ∀ k ≤ r,
      ∃ C : ℝ, ∃ q : ℕ, ∃ κ > 0, ∀ z ≥ 0, ∀ v ∈ K,
        ‖pjet k U H (z,v)‖ ≤ C * polyExp κ q z) :
    ParamSmooth r (Ici 0) U (outwardFlux H) ∧
    (∀ k ≤ r, ∀ x ≥ 0, ∀ w ∈ U,
      pjet k U (outwardFlux H) (x,w) = -(∫ z in Ici x, pjet k U H (z,w))) ∧
    ∀ x ≥ 0, ∀ w ∈ U,
      HasDerivWithinAt (fun y => outwardFlux H (y,w)) (H (x,w)) (Ici 0) x := by
  refine outwardFlux_local r hU hH (fun k hk w hw => ?_)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hw)
  have hsub : Metric.closedBall w (ε/2) ⊆ U := fun v hv => hball (by
    rw [Metric.mem_closedBall] at hv
    exact Metric.mem_ball.2 (by linarith))
  obtain ⟨C,q,κ,hκ,h⟩ := hK _ hsub (isCompact_closedBall _ _) k hk
  exact ⟨_, Metric.closedBall_mem_nhds _ (half_pos hε), _,
    (integrableOn_polyExp hκ q).const_mul C, h⟩

end Compact



end SingularPerturbation.HalfLine
