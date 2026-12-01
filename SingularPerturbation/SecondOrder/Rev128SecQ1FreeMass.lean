import SingularPerturbation.SecondOrder.Rev128SecQ1FreeSourceTail

open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.RegularData
namespace Rev128SecondOrderBarrier.FreeQ1
open Rev127ReviewPlanSecondOrder FullJets Nine MassBounds Tail20
abbrev V2 := ℝ × ℝ
noncomputable def grad (a b : ℝ) : V2 →L[ℝ] ℝ := a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ
private theorem grad_apply (a b : ℝ) (v : V2) : grad a b v = a*v.1 + b*v.2 := rfl
private theorem grad_norm (a b : ℝ) : ‖grad a b‖ ≤ |a|+|b| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (abs_nonneg _) (abs_nonneg _))
  intro v; rw [grad_apply,Real.norm_eq_abs,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (norm_fst_le v) (abs_nonneg _)) (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (norm_snd_le v) (abs_nonneg _)))
private theorem grad_section {F : X → ℝ} {x : ℝ} {v : V2} (hd : DifferentiableAt ℝ F (x,v)) :
    HasFDerivAt (fun w => F (x,w)) (grad (dir F Par.time.vec (x,v)) (dir F Par.level.vec (x,v))) v := by
  have h := hasFDerivAt_section hd.hasFDerivAt
  have eq : grad (dir F Par.time.vec (x,v)) (dir F Par.level.vec (x,v)) = (fderiv ℝ F (x,v)).comp (ContinuousLinearMap.inr ℝ ℝ V2) := by
    apply ContinuousLinearMap.ext; intro w
    have e : ((0:ℝ),w) = w.1 • Par.time.vec + w.2 • Par.level.vec := by ext <;> simp [Par.vec]
    change dir F Par.time.vec (x,v)*w.1 + dir F Par.level.vec (x,v)*w.2 = (fderiv ℝ F (x,v)) (0,w)
    rw [e,map_add,map_smul,map_smul]; simp only [dir,smul_eq_mul,mul_comm]
  rw [eq]; exact h
noncomputable def mass (μ : Measure ℝ) (F : X → ℝ) (v : V2) := ∫ x, F (x,v) ∂μ
private theorem mass_has {S : Set ℝ} {U : Set V2} {v : V2} (hv : U ∈ 𝓝 v)
    {μ : Measure ℝ} (hμ : ∀ᵐ x ∂μ, x ∈ S) {F : X → ℝ} {B : ℝ → ℝ} (bI : Integrable B μ)
    (hc : ∀ x ∈ S, ∀ w ∈ U, ContDiffAt ℝ 1 F (x,w))
    (hM : ∀ w ∈ U, AEStronglyMeasurable (fun x => F (x,w)) μ)
    (hdM : ∀ θ : Par, AEStronglyMeasurable (fun x => dir F θ.vec (x,v)) μ)
    (hb : ∀ x ∈ S, ∀ w ∈ U, |F (x,w)| ≤ B x)
    (hd : ∀ θ : Par, ∀ x ∈ S, ∀ w ∈ U, |dir F θ.vec (x,w)| ≤ B x) :
    HasFDerivAt (mass μ F) (grad (mass μ (dir F Par.time.vec) v) (mass μ (dir F Par.level.vec) v)) v := by
  let G := fun w : V2 => fun x : ℝ => grad (dir F Par.time.vec (x,w)) (dir F Par.level.vec (x,w))
  have h0 := mem_of_mem_nhds hv
  have hG : AEStronglyMeasurable (G v) μ := ((hdM .time).smul_const _).add ((hdM .level).smul_const _)
  have h1 (θ : Par) : Integrable (fun x => dir F θ.vec (x,v)) μ := bI.mono' (hdM θ) (hμ.mono fun x hx => hd θ x hx v h0)
  have deriv := hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun w x => F (x,w)) (F' := G) (bound := fun x => B x + B x) hv
    (Filter.mem_of_superset hv hM) (bI.mono' (hM v h0) (hμ.mono fun x hx => hb x hx v h0)) hG
    (hμ.mono fun x hx w hw => (grad_norm _ _).trans (add_le_add (hd .time x hx w hw) (hd .level x hx w hw))) (bI.add bI)
    (hμ.mono fun x hx w hw => grad_section ((hc x hx w hw).differentiableAt (by norm_num)))
  have eq : (∫ x, G v x ∂μ) = grad (mass μ (dir F Par.time.vec) v) (mass μ (dir F Par.level.vec) v) := by
    unfold G grad mass
    rw [integral_add ((h1 .time).smul_const _) ((h1 .level).smul_const _),integral_smul_const,integral_smul_const]
  rw [← eq]; exact deriv
structure MassDom (S : Set ℝ) (U : Set V2) (μ : Measure ℝ) (F : X → ℝ) : Prop where
  cont : ∀ x ∈ S, ∀ v ∈ U, ContinuousAt F (x,v)
  env : ∃ B : ℝ → ℝ, Integrable B μ ∧ ∀ x ∈ S, ∀ v ∈ U, |F (x,v)| ≤ B x
private theorem mass_meas {S : Set ℝ} (ms : MeasurableSet S) {U : Set V2} {F : X → ℝ}
    (h : MassDom S U (volume.restrict S) F) {v : V2} (hv : v ∈ U) : AEStronglyMeasurable (fun x => F (x,v)) (volume.restrict S) :=
  (show ContinuousOn (fun x => F (x,v)) S from fun x hx => ((h.cont x hx v hv).comp (f := fun y => (y,v)) (by fun_prop)).continuousWithinAt).aestronglyMeasurable ms
private theorem mass_cont {S : Set ℝ} (ms : MeasurableSet S) {U : Set V2} {F : X → ℝ}
    (h : MassDom S U (volume.restrict S) F) {v : V2} (hu : U ∈ 𝓝 v) : ContinuousAt (mass (volume.restrict S) F) v := by
  obtain ⟨b,bi,hb⟩ := h.env
  exact continuousAt_of_dominated (μ := volume.restrict S) (bound := b)
    (Filter.mem_of_superset hu (fun w hw => mass_meas ms h hw))
    (Filter.mem_of_superset hu fun w hw => (ae_restrict_mem (μ := volume) ms).mono fun x hx => hb x hx w hw) bi
    ((ae_restrict_mem (μ := volume) ms).mono fun x hx => (h.cont x hx v (mem_of_mem_nhds hu)).comp (f := fun w => (x,w)) (by fun_prop))
private theorem mass_dom_has {S : Set ℝ} (ms : MeasurableSet S) {U : Set V2} {v : V2} (hu : U ∈ 𝓝 v) {F : X → ℝ}
    (hc : ∀ x ∈ S, ∀ w ∈ U, ContDiffAt ℝ 1 F (x,w))
    (d0 : MassDom S U (volume.restrict S) F) (d1 : ∀ θ : Par, MassDom S U (volume.restrict S) (dir F θ.vec)) :
    HasFDerivAt (mass (volume.restrict S) F) (grad (mass (volume.restrict S) (dir F Par.time.vec) v) (mass (volume.restrict S) (dir F Par.level.vec) v)) v := by
  obtain ⟨B,hB,b⟩ := d0.env; obtain ⟨C,hC,c⟩ := (d1 .time).env; obtain ⟨D,hD,d⟩ := (d1 .level).env
  apply mass_has hu (ae_restrict_mem (μ := volume) ms) ((hB.norm.add hC.norm).add hD.norm) hc (fun _ hw => mass_meas ms d0 hw) (fun θ => mass_meas ms (d1 θ) (mem_of_mem_nhds hu))
  · intro x hx w hw; specialize b x hx w hw; change |F (x,w)| ≤ |B x| + |C x| + |D x|; linarith [le_abs_self (B x),abs_nonneg (C x),abs_nonneg (D x)]
  · intro θ x hx w hw; change |dir F θ.vec (x,w)| ≤ |B x| + |C x| + |D x|; cases θ
    · linarith [c x hx w hw,le_abs_self (C x),abs_nonneg (B x),abs_nonneg (D x)]
    · linarith [d x hx w hw,le_abs_self (D x),abs_nonneg (C x),abs_nonneg (B x)]
theorem mass_c2 {S : Set ℝ} (ms : MeasurableSet S) {U : Set V2} (mU : IsOpen U) {v : V2} (hv : v ∈ U) {F : X → ℝ}
    (hc : ∀ x ∈ S, ∀ w ∈ U, ContDiffAt ℝ 2 F (x,w)) (d0 : MassDom S U (volume.restrict S) F)
    (d1 : ∀ θ : Par, MassDom S U (volume.restrict S) (dir F θ.vec))
    (d2 : ∀ θ η : Par, MassDom S U (volume.restrict S) (dir (dir F θ.vec) η.vec)) :
    ContDiffAt ℝ 2 (mass (volume.restrict S) F) v := by
  let μ := volume.restrict S
  have H (θ : Par) : ContDiffAt ℝ 1 (mass μ (dir F θ.vec)) v := by
    apply (contDiffAt_succ_iff_hasFDerivAt (n := 0)).mpr
    refine ⟨fun w => grad (mass μ (dir (dir F θ.vec) Par.time.vec) w) (mass μ (dir (dir F θ.vec) Par.level.vec) w),⟨U,mU.mem_nhds hv,fun w hw => ?_⟩,?_⟩
    · exact mass_dom_has ms (mU.mem_nhds hw) (fun x hx w hw => ((hc x hx w hw).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const) (d1 θ) (d2 θ)
    · apply contDiffAt_zero.mpr
      refine ⟨U,mU.mem_nhds hv,fun w hw => ?_⟩
      exact (((mass_cont ms (d2 θ .time) (mU.mem_nhds hw)).smul continuousAt_const).add ((mass_cont ms (d2 θ .level) (mU.mem_nhds hw)).smul continuousAt_const)).continuousWithinAt
  apply (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr
  refine ⟨fun w => grad (mass μ (dir F Par.time.vec) w) (mass μ (dir F Par.level.vec) w),⟨U,mU.mem_nhds hv,fun w hw => ?_⟩,?_⟩
  · exact mass_dom_has ms (mU.mem_nhds hw) (fun x hx w hw => (hc x hx w hw).of_le (by norm_num)) d0 d1
  · exact ((H .time).smul contDiffAt_const).add ((H .level).smul contDiffAt_const)
end Rev128SecondOrderBarrier.FreeQ1
