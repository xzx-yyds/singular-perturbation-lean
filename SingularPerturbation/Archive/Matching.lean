import SingularPerturbation.Archive.PhysicalRegularity
import SingularPerturbation.Core
import SingularPerturbation.HalfLine
import SingularPerturbation.Physical
import SingularPerturbation.Range

open Set Classical MeasureTheory
open scoped Topology intervalIntegral
open Diplom
set_option linter.unusedVariables false
open Set Classical MeasureTheory
open scoped Topology
open Set Classical MeasureTheory
open scoped Topology
open Filter MeasureTheory
open scoped Topology
open MeasureTheory Filter
open scoped Topology
namespace DiplomPhysical.Pullback.JointCTwo
open Set Filter ParameterDerivativeContract FirstJet JointVariation SecondCoefficients VariationTime
open scoped Topology ContDiff
theorem strip_step (n : ℕ) {f a b : ℝ → ℝ → ℝ} (hc : ContinuousOn (Function.uncurry f) strip)
    (ha : ContDiffOn ℝ n (Function.uncurry a) strip) (hb : ContDiffOn ℝ n (Function.uncurry b) strip)
    (hs : ∀ s ∈ Ioo (0:ℝ) 1, ∀ t, HasDerivAt (fun z => f z t) (a s t) s)
    (ht : ∀ s ∈ Ioo (0:ℝ) 1, ∀ t, HasDerivAt (f s) (b s t) t) :
    ContDiffOn ℝ ((n : ℕ∞ω)+1) (Function.uncurry f) strip := by
  let O := Ioo (0:ℝ) 1 ×ˢ (univ : Set ℝ)
  have ho : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have sub : O ⊆ strip := fun _ h => ⟨⟨h.1.1.le,h.1.2.le⟩,trivial⟩
  have hcl : closure O = strip := by simp only [O,strip,spatialInterval,closure_prod_eq,closure_Ioo zero_ne_one,closure_univ]
  let T := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)
  let L := fun p : ℝ × ℝ => (T (a p.1 p.2)).coprod (T (b p.1 p.2))
  have hL : ContDiffOn ℝ n L strip := by
    let A := ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ)
    let B := ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℝ (ContinuousLinearMap.snd ℝ ℝ ℝ)
    apply ((A.contDiff.comp_contDiffOn ha).add (B.contDiff.comp_contDiffOn hb)).congr
    intro p _; apply ContinuousLinearMap.ext; intro z; rfl
  have hi (p : ℝ × ℝ) (hp : p ∈ O) : HasFDerivAt (Function.uncurry f) (L p) p := by
    apply HasStrictFDerivAt.hasFDerivAt
    apply hasStrictFDerivAt_uncurry_coprod (f₁ := fun s t => T (a s t)) (f₂ := fun s t => T (b s t))
    · filter_upwards [ho.mem_nhds hp] with q hq; exact (hs _ hq.1 _).hasFDerivAt
    · filter_upwards [ho.mem_nhds hp] with q hq; exact (ht _ hq.1 _).hasFDerivAt
    · exact T.continuous.continuousAt.comp (((ha.continuousOn.mono sub) p hp).continuousAt (ho.mem_nhds hp))
    · exact T.continuous.continuousAt.comp (((hb.continuousOn.mono sub) p hp).continuousAt (ho.mem_nhds hp))
  apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ)).2
  refine ⟨by simp,L,hL,?_⟩
  intro p hp; rw [← hcl]
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv (fun q hq => (hi q hq).differentiableAt.differentiableWithinAt) ((convex_Ioo (0:ℝ) 1).prod (convex_univ : Convex ℝ (univ : Set ℝ))) ho
  · intro q hq; exact (hc q (hcl ▸ hq)).mono sub
  · exact ((hL.continuousOn p hp).mono sub).tendsto.congr' (eventually_nhdsWithin_of_forall (fun q hq => (hi q hq).fderiv.symm))
variable {F Fy Ft : ℝ → ℝ → ℝ → ℝ} {ψ : ℝ → ℝ → ℝ} {u d : ℝ → ℝ} {l r : ℝ}
theorem pullback_two (fam : LocalFamily F Fy Ft ψ u d l r) (hd : ContDiff ℝ 1 d)
    (hF : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => F p.1 (ψ p.1 p.2) p.2) strip)
    (ha : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => alpha Fy ψ p.2 p.1) strip)
    (hb : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => beta Ft ψ p.2 p.1) strip) :
    ContDiffOn ℝ 2 (Function.uncurry ψ) strip := by
  let w := fun s => deriv (ψ s)
  have hw : TimeRegular w := second_time fam ha hb hd
  have he (s t : ℝ) (hs : s ∈ spatialInterval) : w s t = variationalSolution Fy Ft ψ t (d t) s := by
    obtain ⟨_,_,H⟩ := fam t; exact (Averages.c3_of_hypotheses H s hs).deriv
  have hw1 : ContDiffOn ℝ 1 (Function.uncurry w) strip := by
    apply strip_step 0 hw.cont (a := fun s t => alpha Fy ψ t s * w s t + beta Ft ψ t s) (b := fun s t => deriv (w s) t)
    · exact contDiffOn_zero.mpr ((ha.continuousOn.mul hw.cont).add hb.continuousOn)
    · exact contDiffOn_zero.mpr hw.dt
    · intro s hs t; obtain ⟨_,_,H⟩ := fam t
      have hmem := Ioo_subset_Icc_self hs
      have h := (c1_variational_of_hypotheses H).2.2.2.2.1 s hmem
      rw [he s t hmem]
      exact (h.congr (fun z hz => he z t hz) (he s t hmem)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    · intro s hs t; exact (hw.actual s (Ioo_subset_Icc_self hs) t).hasDerivAt
  apply strip_step 1 (a := fun s t => F s (ψ s t) t) (b := w) (solution_joint fam) hF hw1
  · intro s hs t; exact (JointCOne.spatial_on_closed fam s t (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  · intro s hs t; obtain ⟨_,_,H⟩ := fam t
    exact (Averages.c3_of_hypotheses H s (Ioo_subset_Icc_self hs)).differentiableAt.hasDerivAt
theorem physical_of_strip_two {b : ℝ} {x₀ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hc : ContDiffOn ℝ 2 (Function.uncurry (solution b x₀ φ)) strip) (hx : ContDiff ℝ 2 x₀)
    (hn : ∀ t, x₀ t - b ≠ 0) (hm : ∀ p ∈ D, TimeBridge.inverseCoord b p.1 x₀ p.2 ∈ spatialInterval) :
    ContDiffOn ℝ 2 (Function.uncurry φ) D := by
  let g := fun p : ℝ × ℝ => (TimeBridge.inverseCoord b p.1 x₀ p.2,p.2)
  have hg : ContDiff ℝ 2 g := by
    unfold g TimeBridge.inverseCoord
    exact ((contDiff_fst.sub contDiff_const).div ((hx.comp contDiff_snd).sub contDiff_const) (fun p => hn p.2)).prodMk contDiff_snd
  apply (hc.comp hg.contDiffOn (fun p hp => ⟨hm p hp,trivial⟩)).congr
  intro p _
  simp [Function.uncurry,g,solution,TimeBridge.inverseCoord,coordinate,div_mul_cancel₀ _ (hn p.2)]
theorem left_physical_c2 {P : EquationData} {φm φp : ℝ → ℝ → ℝ} (h : ReducedOnSides P φm φp)
    (hx : ContDiff ℝ 2 P.x0) (hA : SliceC2 P.Am P.stateLo P.stateHi (leftClosed P.x0))
    (hf : SliceC2 P.fm P.stateLo P.stateHi (leftClosed P.x0)) (hb : ContDiff ℝ 2 P.um) :
    ContDiffOn ℝ 2 (Function.uncurry φm) (leftClosed P.x0) := by
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have hb1 := hb.of_le h12
  have fam := left_physical_hypotheses h (hx.of_le h12) (hA.of_le h12) (hf.of_le h12) hb1
  have hψ := JointCOne.pullback_c1 fam hb1.continuous_deriv_one
  let ψ := solution (-1) P.x0 φm
  let g := fun p : ℝ × ℝ => (p.1,ψ p.1 p.2,p.2)
  have hg : ContDiffOn ℝ 1 g strip := contDiffOn_fst.prodMk (hψ.prodMk contDiffOn_snd)
  have hm : MapsTo g strip (prism P.stateLo P.stateHi) := fun p hp => ⟨hp.1,left_state_range h p.1 p.2 hp.1,trivial⟩
  have hc := fun s (hs : s ∈ spatialInterval) t => coordinate_left_closed P.x0 s t (h.geometry.interface_inside t).1 hs
  have hF : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => field P.Am P.fm (-1) P.x0 p.1 (ψ p.1 p.2) p.2) strip := by
    intro p hp
    exact ((field_c2_at hx hc hA hf (hm hp) (h.sign_m (coordinate (-1) P.x0 p.1 p.2,p.2) (hc p.1 hp.1 p.2)).ne').of_le h12).comp p (hg p hp) hm
  apply physical_of_strip_two (pullback_two fam (ContDiff.deriv' (n := 1) (hb.of_le (by norm_num))) hF
    (left_direction_c1 h hx hA hf hb1 (0,1,0)) (left_direction_c1 h hx hA hf hb1 (0,0,1))) hx
  · exact fun t => (sub_pos.mpr (h.geometry.interface_inside t).1).ne'
  · intro p hp
    have hL := sub_pos.mpr (h.geometry.interface_inside p.2).1
    exact ⟨div_nonneg (sub_nonneg.mpr hp.1) hL.le, (div_le_one hL).mpr (sub_le_sub_right hp.2 _)⟩
theorem right_physical_c2 {P : EquationData} {φm φp : ℝ → ℝ → ℝ} (h : ReducedOnSides P φm φp)
    (hx : ContDiff ℝ 2 P.x0) (hA : SliceC2 P.Ap P.stateLo P.stateHi (rightClosed P.x0))
    (hf : SliceC2 P.fp P.stateLo P.stateHi (rightClosed P.x0)) (hb : ContDiff ℝ 2 P.up) :
    ContDiffOn ℝ 2 (Function.uncurry φp) (rightClosed P.x0) := by
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have hb1 := hb.of_le h12
  have fam := right_physical_hypotheses h (hx.of_le h12) (hA.of_le h12) (hf.of_le h12) hb1
  have hψ := JointCOne.pullback_c1 fam hb1.continuous_deriv_one
  let ψ := solution 1 P.x0 φp
  let g := fun p : ℝ × ℝ => (p.1,ψ p.1 p.2,p.2)
  have hg : ContDiffOn ℝ 1 g strip := contDiffOn_fst.prodMk (hψ.prodMk contDiffOn_snd)
  have hm : MapsTo g strip (prism P.stateLo P.stateHi) := fun p hp => ⟨hp.1,right_state_range h p.1 p.2 hp.1,trivial⟩
  have hc := fun s (hs : s ∈ spatialInterval) t => coordinate_right_closed P.x0 s t (h.geometry.interface_inside t).2 hs
  have hF : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => field P.Ap P.fp 1 P.x0 p.1 (ψ p.1 p.2) p.2) strip := by
    intro p hp
    exact ((field_c2_at hx hc hA hf (hm hp) (h.sign_p (coordinate 1 P.x0 p.1 p.2,p.2) (hc p.1 hp.1 p.2)).ne).of_le h12).comp p (hg p hp) hm
  apply physical_of_strip_two (pullback_two fam (ContDiff.deriv' (n := 1) (hb.of_le (by norm_num))) hF
    (right_direction_c1 h hx hA hf hb1 (0,1,0)) (right_direction_c1 h hx hA hf hb1 (0,0,1))) hx
  · exact fun t => (sub_neg.mpr (h.geometry.interface_inside t).2).ne
  · intro p hp
    have hL := sub_neg.mpr (h.geometry.interface_inside p.2).2
    exact ⟨div_nonneg_of_nonpos (sub_nonpos.mpr hp.2) hL.le, (div_le_one_of_neg hL).mpr (sub_le_sub_right hp.1 _)⟩
end DiplomPhysical.Pullback.JointCTwo
namespace DiplomPhysical.Pullback.ThirdCoefficients
open Set FirstJet JointVariation ParameterDerivativeContract
open scoped ContDiff
theorem sliceC3_of_data {a : Coeff} {l r e : ℝ} {D : Set (ℝ × ℝ)} (he : 0 ≤ e)
    (ha : ContDiffOn ℝ 3 (fun q : Point × ℝ => a q.1.1 q.1.2.1 q.1.2.2 q.2)
      ((Icc l r ×ˢ D) ×ˢ Icc 0 e)) : SliceC3 a l r D :=
  ha.comp (f := fun q : Point => (q,(0:ℝ))) (by fun_prop) (fun _ h => ⟨h,le_rfl,he⟩)
theorem field_c3_at {A f : Coeff} {b l r : ℝ} {x₀ : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hx : ContDiff ℝ 3 x₀) (hmap : ∀ s ∈ spatialInterval, ∀ t, (coordinate b x₀ s t,t) ∈ D)
    (hA : SliceC3 A l r D) (hf : SliceC3 f l r D) {q : Point} (hq : q ∈ prism l r)
    (hn : A q.2.1 (coordinate b x₀ q.1 q.2.2) q.2.2 0 ≠ 0) :
    ContDiffWithinAt ℝ 3 (fun p : Point => field A f b x₀ p.1 p.2.1 p.2.2) (prism l r) q := by
  let g := fun p : Point => (p.2.1,coordinate b x₀ p.1 p.2.2,p.2.2)
  have hg : ContDiff ℝ 3 g := by unfold g coordinate; fun_prop
  have hm : MapsTo g (prism l r) (Icc l r ×ˢ D) := fun p hp => ⟨hp.2.1,hmap _ hp.1 _⟩
  have hL : ContDiff ℝ 3 (fun p : Point => x₀ p.2.2-b) := by fun_prop
  exact (((hf.comp hg.contDiffOn hm) q hq).neg.div ((hA.comp hg.contDiffOn hm) q hq) hn).mul hL.contDiffAt.contDiffWithinAt
theorem direction_graph_c2 {F : ℝ → ℝ → ℝ → ℝ} {ψ : ℝ → ℝ → ℝ} {l r : ℝ}
    (hlr : l < r) (hc : ContDiffOn ℝ 2 (Function.uncurry ψ) strip)
    (hr : ∀ p ∈ strip, ψ p.1 p.2 ∈ Icc l r)
    (hF : ∀ p ∈ strip, ContDiffWithinAt ℝ 3 (fun q : Point => F q.1 q.2.1 q.2.2) (prism l r) (p.1,ψ p.1 p.2,p.2)) (v : Point) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ => fieldDirection F l r v p.1 (ψ p.1 p.2) p.2) strip := by
  let g := fun p : ℝ × ℝ => (p.1,ψ p.1 p.2,p.2)
  have hg : ContDiffOn ℝ 2 g strip := contDiffOn_fst.prodMk (hc.prodMk contDiffOn_snd)
  have hm : MapsTo g strip (prism l r) := fun p hp => ⟨hp.1,hr p hp,trivial⟩
  have hu : UniqueDiffOn ℝ (prism l r) := uniqueDiffOn_Icc_zero_one.prod ((uniqueDiffOn_Icc hlr).prod uniqueDiffOn_univ)
  intro p hp
  exact ((hF p hp).fderivWithin_right_apply (k := fun _ => v) contDiffWithinAt_const hu (by norm_num) (hm hp)).comp p (hg p hp) hm
theorem solution_c2_from_physical {b : ℝ} {x₀ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hx : ContDiff ℝ 2 x₀) (hφ : ContDiffOn ℝ 2 (Function.uncurry φ) D)
    (hm : ∀ s ∈ spatialInterval, ∀ t, (coordinate b x₀ s t,t) ∈ D) :
    ContDiffOn ℝ 2 (Function.uncurry (solution b x₀ φ)) strip := by
  let g := fun p : ℝ × ℝ => (coordinate b x₀ p.1 p.2,p.2)
  have hg : ContDiff ℝ 2 g := by unfold g coordinate; fun_prop
  exact hφ.comp hg.contDiffOn (fun p hp => hm _ hp.1 _)
theorem left_direction_c2 {P : EquationData} {φm φp : ℝ → ℝ → ℝ} (h : ReducedOnSides P φm φp)
    (hx : ContDiff ℝ 3 P.x0) (hA : SliceC3 P.Am P.stateLo P.stateHi (leftClosed P.x0))
    (hf : SliceC3 P.fm P.stateLo P.stateHi (leftClosed P.x0)) (hb : ContDiff ℝ 2 P.um) (v : Point) :
    let F := field P.Am P.fm (-1) P.x0
    let ψ := solution (-1) P.x0 φm
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ => fieldDirection F P.stateLo P.stateHi v p.1 (ψ p.1 p.2) p.2) strip := by
  have h23 : (2 : ℕ∞ω) ≤ 3 := by norm_num
  have hm (s : ℝ) (hs : s ∈ spatialInterval) (t : ℝ) : (coordinate (-1) P.x0 s t,t) ∈ leftClosed P.x0 :=
    coordinate_left_closed P.x0 s t (h.geometry.interface_inside t).1 hs
  have hφ := JointCTwo.left_physical_c2 h (hx.of_le h23) (hA.of_le h23) (hf.of_le h23) hb
  apply direction_graph_c2 (state_interval_nondegenerate h) (solution_c2_from_physical (hx.of_le h23) hφ hm) (fun p hp => left_state_range h _ _ hp.1)
  intro p hp
  exact field_c3_at hx hm hA hf ⟨hp.1,left_state_range h p.1 p.2 hp.1,trivial⟩ (h.sign_m (coordinate (-1) P.x0 p.1 p.2,p.2) (hm p.1 hp.1 p.2)).ne'
theorem right_direction_c2 {P : EquationData} {φm φp : ℝ → ℝ → ℝ} (h : ReducedOnSides P φm φp)
    (hx : ContDiff ℝ 3 P.x0) (hA : SliceC3 P.Ap P.stateLo P.stateHi (rightClosed P.x0))
    (hf : SliceC3 P.fp P.stateLo P.stateHi (rightClosed P.x0)) (hb : ContDiff ℝ 2 P.up) (v : Point) :
    let F := field P.Ap P.fp 1 P.x0
    let ψ := solution 1 P.x0 φp
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ => fieldDirection F P.stateLo P.stateHi v p.1 (ψ p.1 p.2) p.2) strip := by
  have h23 : (2 : ℕ∞ω) ≤ 3 := by norm_num
  have hm (s : ℝ) (hs : s ∈ spatialInterval) (t : ℝ) : (coordinate 1 P.x0 s t,t) ∈ rightClosed P.x0 :=
    coordinate_right_closed P.x0 s t (h.geometry.interface_inside t).2 hs
  have hφ := JointCTwo.right_physical_c2 h (hx.of_le h23) (hA.of_le h23) (hf.of_le h23) hb
  apply direction_graph_c2 (state_interval_nondegenerate h) (solution_c2_from_physical (hx.of_le h23) hφ hm) (fun p hp => right_state_range h _ _ hp.1)
  intro p hp
  exact field_c3_at hx hm hA hf ⟨hp.1,right_state_range h p.1 p.2 hp.1,trivial⟩ (h.sign_p (coordinate 1 P.x0 p.1 p.2,p.2) (hm p.1 hp.1 p.2)).ne
end DiplomPhysical.Pullback.ThirdCoefficients
namespace DiplomPhysical.Pullback.VariationTwo
open Set Filter MeasureTheory ParameterDerivativeContract FirstJet JointVariation JointCTwo VariationTime ThirdCoefficients
open scoped Topology intervalIntegral ContDiff
theorem primitive_dt_formula {f : ℝ → ℝ → ℝ} (h : TimeRegular f) {s : ℝ} (hs : s ∈ spatialInterval) (t : ℝ) :
    HasDerivAt (fun z => ∫ q in (0:ℝ)..s, f q z) (∫ q in (0:ℝ)..s, deriv (f q) t) t := by
  let c := fun q : ℝ => (projIcc 0 1 zero_le_one q : ℝ)
  have hc : Continuous c := continuous_subtype_val.comp (continuous_projIcc (h := (zero_le_one : (0:ℝ) ≤ 1)))
  have hm (q : ℝ) : c q ∈ spatialInterval := (projIcc 0 1 zero_le_one q).property
  have heq {s : ℝ} (hs : s ∈ spatialInterval) (g : ℝ → ℝ) : (∫ q in (0:ℝ)..s, g (c q)) = ∫ q in (0:ℝ)..s, g q := by
    apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le hs.1] at hq
    simp only [c,projIcc_of_mem zero_le_one (show q ∈ Icc (0:ℝ) 1 from ⟨hq.1,hq.2.trans hs.2⟩)]
  have H := DiplomEngine.FirstOrderGeneral.integral_hasDerivAt_of_continuous_partial
    (fun q t => f (c q) t) (fun q t => deriv (f (c q)) t)
    (h.cont.comp_continuous ((hc.comp continuous_fst).prodMk continuous_snd) (fun p => ⟨hm p.1,trivial⟩))
    (h.dt.comp_continuous ((hc.comp continuous_fst).prodMk continuous_snd) (fun p => ⟨hm p.1,trivial⟩))
    (fun q z => (h.actual _ (hm q) z).hasDerivAt) 0 s t
  have eqf : (fun z => ∫ q in (0:ℝ)..s, f (c q) z) = (fun z => ∫ q in (0:ℝ)..s, f q z) := funext (fun z => heq hs (fun q => f q z))
  rw [eqf,heq hs (fun q => deriv (f q) t)] at H
  exact H
theorem slice_dt_regular (n : ℕ) {f : ℝ → ℝ → ℝ} (hf : ContDiffOn ℝ ((n : ℕ∞ω)+1) (Function.uncurry f) strip) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ => deriv (f p.1) p.2) strip := by
  have hu : UniqueDiffOn ℝ strip := uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ
  have hD : ContDiffOn ℝ n (fun p : ℝ × ℝ => fderivWithin ℝ (Function.uncurry f) strip p (0,1)) strip := fun p hp =>
    (hf p hp).fderivWithin_right_apply (k := fun _ => (0,1)) contDiffWithinAt_const hu le_rfl hp
  apply hD.congr
  intro p hp
  have h1 : ContDiffOn ℝ 1 (Function.uncurry f) strip := hf.of_le (by simp)
  have H := (h1.differentiableOn one_ne_zero p hp).hasFDerivWithinAt
  have hpath : HasDerivAt (fun z : ℝ => (p.1,z)) (0,1) p.2 := (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact (H.comp_hasDerivAt p.2 hpath (Eventually.of_forall (fun z => (show (p.1,z) ∈ strip from ⟨hp.1,trivial⟩)))).deriv
theorem primitive_order (n : ℕ) {f : ℝ → ℝ → ℝ} (hf : ContDiffOn ℝ n (Function.uncurry f) strip) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ => ∫ q in (0:ℝ)..p.1, f q p.2) strip := by
  induction n generalizing f with
  | zero => exact contDiffOn_zero.mpr (strip_primitive hf.continuousOn)
  | succ n ih =>
    have h1 : ContDiffOn ℝ 1 (Function.uncurry f) strip := hf.of_le (by simp)
    apply strip_step n (f := fun s t => ∫ q in (0:ℝ)..s, f q t) (a := f)
      (b := fun s t => ∫ q in (0:ℝ)..s, deriv (f q) t) (strip_primitive hf.continuousOn) (hf.of_le (by simp))
    · exact ih (f := fun s t => deriv (f s) t) (slice_dt_regular n hf)
    · intro s hs t
      have hsec : ContinuousOn (fun q => f q t) spatialInterval := hf.continuousOn.comp
        (f := fun q => (q,t)) (continuousOn_id.prodMk continuousOn_const) (fun _ h => ⟨h,trivial⟩)
      exact (FiniteInterval.primitive_hasDerivWithinAt hsec s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    · intro s hs t; exact primitive_dt_formula (of_strip_c1 h1) (Ioo_subset_Icc_self hs) t
theorem variation_c2 {Fy Ft : ℝ → ℝ → ℝ → ℝ} {ψ : ℝ → ℝ → ℝ} {d : ℝ → ℝ}
    (ha : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => alpha Fy ψ p.2 p.1) strip)
    (hb : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => beta Ft ψ p.2 p.1) strip) (hd : ContDiff ℝ 2 d) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ => variationalSolution Fy Ft ψ p.2 (d p.2) p.1) strip := by
  have hE : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => integratingFactor Fy ψ p.2 p.1) strip :=
    Real.contDiff_exp.comp_contDiffOn (primitive_order 2 (f := fun s t => alpha Fy ψ t s) ha)
  have hQ := hb.div hE (fun p _ => (Real.exp_pos _).ne')
  exact hE.mul ((hd.comp contDiff_snd).contDiffOn.add (primitive_order 2 (f := fun s t => beta Ft ψ t s / integratingFactor Fy ψ t s) hQ))
theorem actual_variation_c2 {F Fy Ft : ℝ → ℝ → ℝ → ℝ} {ψ : ℝ → ℝ → ℝ} {u d : ℝ → ℝ} {l r : ℝ}
    (fam : LocalFamily F Fy Ft ψ u d l r) (ha : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => alpha Fy ψ p.2 p.1) strip)
    (hb : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => beta Ft ψ p.2 p.1) strip) (hd : ContDiff ℝ 2 d) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ => deriv (ψ p.1) p.2) strip := by
  apply (variation_c2 ha hb hd).congr
  intro p hp
  obtain ⟨_,_,H⟩ := fam p.2
  exact (Averages.c3_of_hypotheses H p.1 hp.1).deriv
theorem left_dt_c2 {P : EquationData} {φm φp : ℝ → ℝ → ℝ} (h : ReducedOnSides P φm φp)
    (hx : ContDiff ℝ 3 P.x0) (hA : SliceC3 P.Am P.stateLo P.stateHi (leftClosed P.x0))
    (hf : SliceC3 P.fm P.stateLo P.stateHi (leftClosed P.x0)) (hb : ContDiff ℝ 3 P.um) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ => deriv (solution (-1) P.x0 φm p.1) p.2) strip := by
  have h13 : (1 : ℕ∞ω) ≤ 3 := by norm_num
  have hb2 : ContDiff ℝ 2 P.um := hb.of_le (by norm_num)
  exact actual_variation_c2 (left_physical_hypotheses h (hx.of_le h13) (hA.of_le h13) (hf.of_le h13) (hb.of_le h13))
    (left_direction_c2 h hx hA hf hb2 (0,1,0)) (left_direction_c2 h hx hA hf hb2 (0,0,1)) (ContDiff.deriv' (n := 2) (hb.of_le (by norm_num)))
theorem right_dt_c2 {P : EquationData} {φm φp : ℝ → ℝ → ℝ} (h : ReducedOnSides P φm φp)
    (hx : ContDiff ℝ 3 P.x0) (hA : SliceC3 P.Ap P.stateLo P.stateHi (rightClosed P.x0))
    (hf : SliceC3 P.fp P.stateLo P.stateHi (rightClosed P.x0)) (hb : ContDiff ℝ 3 P.up) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ => deriv (solution 1 P.x0 φp p.1) p.2) strip := by
  have h13 : (1 : ℕ∞ω) ≤ 3 := by norm_num
  have hb2 : ContDiff ℝ 2 P.up := hb.of_le (by norm_num)
  exact actual_variation_c2 (right_physical_hypotheses h (hx.of_le h13) (hA.of_le h13) (hf.of_le h13) (hb.of_le h13))
    (right_direction_c2 h hx hA hf hb2 (0,1,0)) (right_direction_c2 h hx hA hf hb2 (0,0,1)) (ContDiff.deriv' (n := 2) (hb.of_le (by norm_num)))
end DiplomPhysical.Pullback.VariationTwo
namespace DiplomPhysical.Pullback.JointCThree
open Set ParameterDerivativeContract FirstJet JointVariation JointCTwo ThirdCoefficients VariationTwo
open scoped ContDiff
theorem pullback_three {F Fy Ft : ℝ → ℝ → ℝ → ℝ} {ψ : ℝ → ℝ → ℝ} {u d : ℝ → ℝ} {l r : ℝ}
    (fam : LocalFamily F Fy Ft ψ u d l r)
    (hF : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => F p.1 (ψ p.1 p.2) p.2) strip)
    (hw : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => deriv (ψ p.1) p.2) strip) :
    ContDiffOn ℝ 3 (Function.uncurry ψ) strip := by
  apply strip_step 2 (a := fun s t => F s (ψ s t) t) (b := fun s => deriv (ψ s)) (solution_joint fam) hF hw
  · intro s hs t; exact (JointCOne.spatial_on_closed fam s t (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  · intro s hs t; obtain ⟨_,_,H⟩ := fam t
    exact (Averages.c3_of_hypotheses H s (Ioo_subset_Icc_self hs)).differentiableAt.hasDerivAt
theorem physical_of_strip_three {b : ℝ} {x₀ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hc : ContDiffOn ℝ 3 (Function.uncurry (solution b x₀ φ)) strip) (hx : ContDiff ℝ 3 x₀)
    (hn : ∀ t, x₀ t - b ≠ 0) (hm : ∀ p ∈ D, TimeBridge.inverseCoord b p.1 x₀ p.2 ∈ spatialInterval) :
    ContDiffOn ℝ 3 (Function.uncurry φ) D := by
  let g := fun p : ℝ × ℝ => (TimeBridge.inverseCoord b p.1 x₀ p.2,p.2)
  have hg : ContDiff ℝ 3 g := by
    unfold g TimeBridge.inverseCoord
    exact ((contDiff_fst.sub contDiff_const).div ((hx.comp contDiff_snd).sub contDiff_const) (fun p => hn p.2)).prodMk contDiff_snd
  apply (hc.comp hg.contDiffOn (fun p hp => ⟨hm p hp,trivial⟩)).congr
  intro p _
  simp [Function.uncurry,g,solution,TimeBridge.inverseCoord,coordinate,div_mul_cancel₀ _ (hn p.2)]
theorem left_physical_c3 {P : EquationData} {φm φp : ℝ → ℝ → ℝ} (h : ReducedOnSides P φm φp)
    (hx : ContDiff ℝ 3 P.x0) (hA : SliceC3 P.Am P.stateLo P.stateHi (leftClosed P.x0))
    (hf : SliceC3 P.fm P.stateLo P.stateHi (leftClosed P.x0)) (hb : ContDiff ℝ 3 P.um) :
    ContDiffOn ℝ 3 (Function.uncurry φm) (leftClosed P.x0) := by
  have h13 : (1 : ℕ∞ω) ≤ 3 := by norm_num
  have h23 : (2 : ℕ∞ω) ≤ 3 := by norm_num
  have fam := left_physical_hypotheses h (hx.of_le h13) (hA.of_le h13) (hf.of_le h13) (hb.of_le h13)
  have hc (s : ℝ) (hs : s ∈ spatialInterval) (t : ℝ) : (coordinate (-1) P.x0 s t,t) ∈ leftClosed P.x0 :=
    coordinate_left_closed P.x0 s t (h.geometry.interface_inside t).1 hs
  let ψ := solution (-1) P.x0 φm
  have hψ := solution_c2_from_physical (hx.of_le h23) (left_physical_c2 h (hx.of_le h23) (hA.of_le h23) (hf.of_le h23) (hb.of_le h23)) hc
  let g := fun p : ℝ × ℝ => (p.1,ψ p.1 p.2,p.2)
  have hg : ContDiffOn ℝ 2 g strip := contDiffOn_fst.prodMk (hψ.prodMk contDiffOn_snd)
  have hm : MapsTo g strip (prism P.stateLo P.stateHi) := fun p hp => ⟨hp.1,left_state_range h p.1 p.2 hp.1,trivial⟩
  have hF : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => field P.Am P.fm (-1) P.x0 p.1 (ψ p.1 p.2) p.2) strip := by
    intro p hp
    exact ((field_c3_at hx hc hA hf (hm hp) (h.sign_m (coordinate (-1) P.x0 p.1 p.2,p.2) (hc p.1 hp.1 p.2)).ne').of_le h23).comp p (hg p hp) hm
  apply physical_of_strip_three (pullback_three fam hF (left_dt_c2 h hx hA hf hb)) hx
  · exact fun t => (sub_pos.mpr (h.geometry.interface_inside t).1).ne'
  · intro p hp
    have hL := sub_pos.mpr (h.geometry.interface_inside p.2).1
    exact ⟨div_nonneg (sub_nonneg.mpr hp.1) hL.le, (div_le_one hL).mpr (sub_le_sub_right hp.2 _)⟩
theorem left_trace_c3 {P : EquationData} {φm φp : ℝ → ℝ → ℝ} (h : ReducedOnSides P φm φp)
    (hx : ContDiff ℝ 3 P.x0) (hA : SliceC3 P.Am P.stateLo P.stateHi (leftClosed P.x0))
    (hf : SliceC3 P.fm P.stateLo P.stateHi (leftClosed P.x0)) (hb : ContDiff ℝ 3 P.um) :
    ContDiff ℝ 3 (fun t => φm (P.x0 t) t) := by
  apply contDiffOn_univ.mp
  apply (left_physical_c3 h hx hA hf hb).comp (f := fun t => (P.x0 t,t)) (hx.prodMk contDiff_id).contDiffOn
  intro t _
  exact ⟨(h.geometry.interface_inside t).1.le,le_rfl⟩
theorem right_physical_c3 {P : EquationData} {φm φp : ℝ → ℝ → ℝ} (h : ReducedOnSides P φm φp)
    (hx : ContDiff ℝ 3 P.x0) (hA : SliceC3 P.Ap P.stateLo P.stateHi (rightClosed P.x0))
    (hf : SliceC3 P.fp P.stateLo P.stateHi (rightClosed P.x0)) (hb : ContDiff ℝ 3 P.up) :
    ContDiffOn ℝ 3 (Function.uncurry φp) (rightClosed P.x0) := by
  have h13 : (1 : ℕ∞ω) ≤ 3 := by norm_num
  have h23 : (2 : ℕ∞ω) ≤ 3 := by norm_num
  have fam := right_physical_hypotheses h (hx.of_le h13) (hA.of_le h13) (hf.of_le h13) (hb.of_le h13)
  have hc (s : ℝ) (hs : s ∈ spatialInterval) (t : ℝ) : (coordinate 1 P.x0 s t,t) ∈ rightClosed P.x0 :=
    coordinate_right_closed P.x0 s t (h.geometry.interface_inside t).2 hs
  let ψ := solution 1 P.x0 φp
  have hψ := solution_c2_from_physical (hx.of_le h23) (right_physical_c2 h (hx.of_le h23) (hA.of_le h23) (hf.of_le h23) (hb.of_le h23)) hc
  let g := fun p : ℝ × ℝ => (p.1,ψ p.1 p.2,p.2)
  have hg : ContDiffOn ℝ 2 g strip := contDiffOn_fst.prodMk (hψ.prodMk contDiffOn_snd)
  have hm : MapsTo g strip (prism P.stateLo P.stateHi) := fun p hp => ⟨hp.1,right_state_range h p.1 p.2 hp.1,trivial⟩
  have hF : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => field P.Ap P.fp 1 P.x0 p.1 (ψ p.1 p.2) p.2) strip := by
    intro p hp
    exact ((field_c3_at hx hc hA hf (hm hp) (h.sign_p (coordinate 1 P.x0 p.1 p.2,p.2) (hc p.1 hp.1 p.2)).ne).of_le h23).comp p (hg p hp) hm
  apply physical_of_strip_three (pullback_three fam hF (right_dt_c2 h hx hA hf hb)) hx
  · exact fun t => (sub_neg.mpr (h.geometry.interface_inside t).2).ne
  · intro p hp
    have hL := sub_neg.mpr (h.geometry.interface_inside p.2).2
    exact ⟨div_nonneg_of_nonpos (sub_nonpos.mpr hp.2) hL.le, (div_le_one_of_neg hL).mpr (sub_le_sub_right hp.1 _)⟩
theorem right_trace_c3 {P : EquationData} {φm φp : ℝ → ℝ → ℝ} (h : ReducedOnSides P φm φp)
    (hx : ContDiff ℝ 3 P.x0) (hA : SliceC3 P.Ap P.stateLo P.stateHi (rightClosed P.x0))
    (hf : SliceC3 P.fp P.stateLo P.stateHi (rightClosed P.x0)) (hb : ContDiff ℝ 3 P.up) :
    ContDiff ℝ 3 (fun t => φp (P.x0 t) t) := by
  apply contDiffOn_univ.mp
  apply (right_physical_c3 h hx hA hf hb).comp (f := fun t => (P.x0 t,t)) (hx.prodMk contDiff_id).contDiffOn
  intro t _
  exact ⟨le_rfl,(h.geometry.interface_inside t).2.le⟩
end DiplomPhysical.Pullback.JointCThree
namespace DiplomPhysical.Pullback.MatchingIntegral
open Set MeasureTheory FirstJet ThirdCoefficients JointVariation VariationTwo JointCThree
open scoped Topology intervalIntegral
theorem state_primitive (n : ℕ) {l r : ℝ} (hl : l < r) {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ n (Function.uncurry f) (Icc l r ×ˢ univ)) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ => ∫ y in l..p.1, f y p.2) (Icc l r ×ˢ univ) := by
  let L := r-l
  have hL : 0 < L := sub_pos.mpr hl
  let g := fun s t => f (L*s+l) t
  have hg : ContDiffOn ℝ n (Function.uncurry g) strip := by
    apply hf.comp (f := fun p : ℝ × ℝ => (L*p.1+l,p.2)) (by fun_prop)
    intro p hp
    have hs := hp.1
    change 0 ≤ p.1 ∧ p.1 ≤ 1 at hs
    exact ⟨⟨by nlinarith [mul_nonneg hL.le hs.1],by dsimp [L]; nlinarith [mul_nonneg hL.le (sub_nonneg.mpr hs.2)]⟩,trivial⟩
  have hI := primitive_order n hg
  let k := fun p : ℝ × ℝ => ((p.1-l)/L,p.2)
  have hk : ContDiff ℝ n k := by unfold k; fun_prop
  have hm : MapsTo k (Icc l r ×ˢ univ) strip := fun p hp => ⟨⟨div_nonneg (sub_nonneg.mpr hp.1.1) hL.le,(div_le_one hL).mpr (sub_le_sub_right hp.1.2 l)⟩,trivial⟩
  apply ((contDiffOn_const (c := L)).mul (hI.comp hk.contDiffOn hm)).congr
  intro p _
  have H := intervalIntegral.smul_integral_comp_mul_add (a := (0:ℝ)) (b := (p.1-l)/L) (fun y => f y p.2) L l
  have he : L*((p.1-l)/L)+l = p.1 := by field_simp [hL.ne']; ring
  change (∫ y in l..p.1, f y p.2) = L * ∫ x in (0:ℝ)..(p.1-l)/L, f (L*x+l) p.2
  simpa only [smul_eq_mul,mul_zero,zero_add,he] using H.symm
theorem moving_integral {l r : ℝ} (hl : l < r) {f : ℝ → ℝ → ℝ} {e : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 (Function.uncurry f) (Icc l r ×ˢ univ)) (he : ContDiff ℝ 3 e)
    (hr : ∀ t, e t ∈ Icc l r) :
    ContDiffOn ℝ 3 (fun q : ℝ × ℝ => ∫ y in e q.1..q.2, f y q.1) (univ ×ˢ Icc l r) := by
  have hI := state_primitive 3 hl hf
  have htop := hI.comp (f := fun q : ℝ × ℝ => (q.2,q.1)) (contDiff_snd.prodMk contDiff_fst).contDiffOn
    (s := univ ×ˢ Icc l r) (fun _ h => ⟨h.2,trivial⟩)
  have hbot := hI.comp (f := fun q : ℝ × ℝ => (e q.1,q.1)) ((he.comp contDiff_fst).prodMk contDiff_fst).contDiffOn
    (s := univ ×ˢ Icc l r) (fun q _ => ⟨hr q.1,trivial⟩)
  apply (htop.sub hbot).congr
  intro q hq
  have hc : ContinuousOn (fun y => f y q.1) (Icc l r) := hf.continuousOn.comp (f := fun y => (y,q.1))
    (continuousOn_id.prodMk continuousOn_const) (fun _ h => ⟨h,trivial⟩)
  have hi (a b : ℝ) (ha : a ∈ Icc l r) (hb : b ∈ Icc l r) : IntervalIntegrable (fun y => f y q.1) volume a b :=
    (hc.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have H := intervalIntegral.integral_add_adjacent_intervals (hi l _ ⟨le_rfl,hl.le⟩ (hr q.1)) (hi _ _ (hr q.1) hq.2)
  change _ = (∫ y in l..q.2, f y q.1) - ∫ y in l..e q.1, f y q.1
  linarith
theorem physical_H0_c3 {P : EquationData} {φm φp : ℝ → ℝ → ℝ} (h : ReducedOnSides P φm φp)
    (hx : ContDiff ℝ 3 P.x0) (hAm : SliceC3 P.Am P.stateLo P.stateHi (leftClosed P.x0))
    (hfm : SliceC3 P.fm P.stateLo P.stateHi (leftClosed P.x0)) (hum : ContDiff ℝ 3 P.um)
    (hAp : SliceC3 P.Ap P.stateLo P.stateHi (rightClosed P.x0))
    (hfp : SliceC3 P.fp P.stateLo P.stateHi (rightClosed P.x0)) (hup : ContDiff ℝ 3 P.up) :
    ContDiffOn ℝ 3 (fun q : ℝ × ℝ => Diplom.H0 P.Am P.Ap P.x0 φm φp q.1 q.2) (univ ×ˢ Icc P.stateLo P.stateHi) := by
  have hm t : (P.x0 t,t) ∈ leftClosed P.x0 := ⟨(h.geometry.interface_inside t).1.le,le_rfl⟩
  have hp t : (P.x0 t,t) ∈ rightClosed P.x0 := ⟨le_rfl,(h.geometry.interface_inside t).2.le⟩
  let g := fun q : ℝ × ℝ => (q.1,P.x0 q.2,q.2)
  have hg : ContDiff ℝ 3 g := contDiff_fst.prodMk ((hx.comp contDiff_snd).prodMk contDiff_snd)
  have hM := moving_integral (f := fun y t => P.Am y (P.x0 t) t 0) (state_interval_nondegenerate h)
    (hAm.comp hg.contDiffOn (fun q hq => ⟨hq.1,hm q.2⟩)) (left_trace_c3 h hx hAm hfm hum) (fun t => h.range_m _ (hm t))
  have hP := moving_integral (f := fun y t => P.Ap y (P.x0 t) t 0) (state_interval_nondegenerate h)
    (hAp.comp hg.contDiffOn (fun q hq => ⟨hq.1,hp q.2⟩)) (right_trace_c3 h hx hAp hfp hup) (fun t => h.range_p _ (hp t))
  exact hP.sub hM
end DiplomPhysical.Pullback.MatchingIntegral
namespace DiplomPhysical.Pullback.PhysicalRoot
open Set Filter FirstJet ThirdCoefficients JointCThree MatchingIntegral DiplomEngine.FirstOrderGeneral.RootRegularity
open scoped Topology intervalIntegral
def InterfacePeriodic (P : EquationData) (A : Coeff) : Prop :=
  ∀ y ∈ Icc P.stateLo P.stateHi, ∀ t, A y (P.x0 t) (t+P.T) 0 = A y (P.x0 t) t 0
theorem periodic_on_states {P : EquationData} {φm φp : ℝ → ℝ → ℝ} (h : ReducedOnSides P φm φp)
    (hm : InterfacePeriodic P P.Am) (hp : InterfacePeriodic P P.Ap) (q : ℝ) (hq : q ∈ Icc P.stateLo P.stateHi) :
    Function.Periodic (fun t => Diplom.H0 P.Am P.Ap P.x0 φm φp t q) P.T := by
  intro t
  have hl : (P.x0 t,t) ∈ leftClosed P.x0 := ⟨(h.geometry.interface_inside t).1.le,le_rfl⟩
  have hr : (P.x0 t,t) ∈ rightClosed P.x0 := ⟨le_rfl,(h.geometry.interface_inside t).2.le⟩
  simp only [Diplom.H0,h.geometry.interface_periodic,h.periodic_m _ hl,h.periodic_p _ hr]
  exact congrArg₂ (· - ·) (intervalIntegral.integral_congr (fun y hy => hp y (uIcc_subset_Icc (h.range_p _ hr) hq hy) t))
    (intervalIntegral.integral_congr (fun y hy => hm y (uIcc_subset_Icc (h.range_m _ hl) hq hy) t))
theorem unique_in_states {F : ℝ → ℝ → ℝ} {a b p : ℝ → ℝ} {T l r : ℝ}
    (hF : ∀ z ∈ Icc l r, Function.Periodic (fun t => F t z) T) (ha : Function.Periodic a T) (hb : Function.Periodic b T)
    (hr : ∀ t, Ioo (a t) (b t) ⊆ Icc l r) (hp : Function.Periodic p T) (hin : ∀ t, p t ∈ Ioo (a t) (b t))
    (hz : ∀ t, F t (p t) = 0) (hu : ∀ q : ℝ → ℝ, Function.Periodic q T → (∀ t, q t ∈ Ioo (a t) (b t)) → (∀ t, F t (q t) = 0) → q = p)
    (t z : ℝ) (hi : z ∈ Ioo (a t) (b t)) (hzero : F t z = 0) : z = p t := by
  classical
  let G := fun t z => if z ∈ Icc l r then F t z else 0
  have agree (t z : ℝ) (h : z ∈ Ioo (a t) (b t)) : G t z = F t z := ite_eq_left (hr t h)
  apply pointwise_unique_of_periodic_selection_unique G a b p T _ ha hb hp hin _ _ t z hi ((agree t z hi).trans hzero)
  · intro z s; by_cases h : z ∈ Icc l r
    · simpa only [G,ite_eq_left h] using hF z h s
    · simp only [G,ite_eq_right h]
  · exact fun t => (agree t _ (hin t)).trans (hz t)
  · exact fun q hper hi hroot => hu q hper hi (fun t => (agree t _ (hi t)).symm.trans (hroot t))
theorem physical_root_c3 {P : EquationData} {φm φp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} (h : ReducedOnSides P φm φp)
    (hx : ContDiff ℝ 3 P.x0) (hAm : SliceC3 P.Am P.stateLo P.stateHi (leftClosed P.x0))
    (hfm : SliceC3 P.fm P.stateLo P.stateHi (leftClosed P.x0)) (hum : ContDiff ℝ 3 P.um)
    (hAp : SliceC3 P.Ap P.stateLo P.stateHi (rightClosed P.x0))
    (hfp : SliceC3 P.fp P.stateLo P.stateHi (rightClosed P.x0)) (hup : ContDiff ℝ 3 P.up)
    (hmper : InterfacePeriodic P P.Am) (hpper : InterfacePeriodic P P.Ap)
    (tr : Diplom.Transversality P.Am P.Ap P.x0 φm φp P.T p₀) : ContDiff ℝ 3 p₀ := by
  have hm t : (P.x0 t,t) ∈ leftClosed P.x0 := ⟨(h.geometry.interface_inside t).1.le,le_rfl⟩
  have hp t : (P.x0 t,t) ∈ rightClosed P.x0 := ⟨le_rfl,(h.geometry.interface_inside t).2.le⟩
  let a := fun t => φm (P.x0 t) t
  let b := fun t => φp (P.x0 t) t
  have ha : Function.Periodic a P.T := fun t => by simpa only [a,h.geometry.interface_periodic] using h.periodic_m _ (hm t)
  have hb : Function.Periodic b P.T := fun t => by simpa only [b,h.geometry.interface_periodic] using h.periodic_p _ (hp t)
  have hi (t q : ℝ) (hq : q ∈ Ioo (a t) (b t)) : q ∈ Ioo P.stateLo P.stateHi :=
    ⟨lt_of_le_of_lt (h.range_m _ (hm t)).1 hq.1,lt_of_lt_of_le hq.2 (h.range_p _ (hp t)).2⟩
  have HH := physical_H0_c3 h hx hAm hfm hum hAp hfp hup
  apply contDiff_iff_contDiffAt.mpr
  intro t
  have hq := hi t _ (tr.in_interval t)
  have hN : univ ×ˢ Icc P.stateLo P.stateHi ∈ 𝓝 (t,p₀ t) := prod_mem_nhds univ_mem (Icc_mem_nhds hq.1 hq.2)
  exact unique_root_contDiffAt_of_partial_ne_zero (fun q => Diplom.H0 P.Am P.Ap P.x0 φm φp q.1 q.2) a b p₀ t 3 (by decide)
    ((HH _ ⟨trivial,Ioo_subset_Icc_self hq⟩).contDiffAt hN) (tr.deriv_neg t).ne
    (left_trace_c3 h hx hAm hfm hum).continuous.continuousAt (right_trace_c3 h hx hAp hfp hup).continuous.continuousAt
    (tr.in_interval t) (tr.root t) (unique_in_states (periodic_on_states h hmper hpper) ha hb
      (fun t _ hq => Ioo_subset_Icc_self (hi t _ hq)) tr.periodic tr.in_interval tr.root tr.unique)
end DiplomPhysical.Pullback.PhysicalRoot
namespace DiplomPhysical.Pullback.PeriodicPhase
open Set MeasureTheory
open scoped intervalIntegral Topology
def sample (a b θ : ℝ) := a + θ*(b-a)
theorem sample_mem {a b l r θ : ℝ} (ha : a ∈ Icc l r) (hb : b ∈ Icc l r) (hθ : θ ∈ Icc (0:ℝ) 1) : sample a b θ ∈ Icc l r :=
  (convex_Icc l r : Convex ℝ (Icc l r)).add_smul_sub_mem ha hb hθ
noncomputable def mean (A : ℝ → ℝ → ℝ) (a b : ℝ) (t : ℝ) := ∫ θ in (0:ℝ)..1, A (sample a b θ) t
theorem integral_eq_length_mean (A : ℝ → ℝ → ℝ) (a b t : ℝ) :
    (∫ y in a..b, A y t) = (b-a)*mean A a b t := by
  have H := intervalIntegral.smul_integral_comp_mul_add (a := (0:ℝ)) (b := 1) (fun y => A y t) (b-a) a
  simp only [smul_eq_mul,mul_zero,zero_add,mul_one,sub_add_cancel] at H
  simpa only [sample,mean,mul_comm,add_comm] using H.symm
theorem mean_self (A : ℝ → ℝ → ℝ) (a t : ℝ) : mean A a a t = A a t := by simp [mean,sample]
theorem mean_joint {A : ℝ → ℝ → ℝ} {l r : ℝ} (hlr : l ≤ r)
    (hA : ContinuousOn (Function.uncurry A) (Icc l r ×ˢ univ)) {e p : ℝ → ℝ} (he : Continuous e) (hp : Continuous p)
    (her : ∀ t, e t ∈ Icc l r) (hpr : ∀ t, p t ∈ Icc l r) :
    ContinuousOn (fun z : ℝ × ℝ => mean A (e z.2) (sample (e z.2) (p z.2) z.1) z.2) (Icc 0 1 ×ˢ univ) := by
  let c := fun y : ℝ => (projIcc l r hlr y : ℝ)
  have hc : Continuous c := continuous_subtype_val.comp (continuous_projIcc (h := hlr))
  let f := fun z : ℝ × ℝ => fun q : ℝ => A (c (sample (e z.2) (sample (e z.2) (p z.2) z.1) q)) z.2
  have hf : Continuous (Function.uncurry f) := by
    apply hA.comp_continuous (f := fun z : (ℝ × ℝ) × ℝ => (c (sample (e z.1.2) (sample (e z.1.2) (p z.1.2) z.1.1) z.2),z.1.2))
    · unfold sample; fun_prop
    · exact fun _ => ⟨(projIcc l r hlr _).property,trivial⟩
  apply (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hf 0 1).continuousOn.congr
  intro z hz
  apply intervalIntegral.integral_congr
  intro q hq
  rw [uIcc_of_le zero_le_one] at hq
  have h := sample_mem (her z.2) (sample_mem (her z.2) (hpr z.2) hz.1) hq
  simp only [f,c,projIcc_of_mem hlr h]
theorem uniform_ratio {A : ℝ → ℝ → ℝ} {l r T : ℝ} {e p : ℝ → ℝ} (hT : 0 < T) (hlr : l ≤ r)
    (hA : ContinuousOn (Function.uncurry A) (Icc l r ×ˢ univ)) (hper : ∀ y ∈ Icc l r, Function.Periodic (A y) T)
    (he : Continuous e) (hp : Continuous p) (ep : Function.Periodic e T) (pp : Function.Periodic p T)
    (her : ∀ t, e t ∈ Icc l r) (hpr : ∀ t, p t ∈ Icc l r) (hn : ∀ t, A (e t) t ≠ 0)
    (hphase : ∀ t θ, θ ∈ Icc (0:ℝ) 1 → sample (e t) (p t) θ ≠ e t → (∫ y in e t..sample (e t) (p t) θ, A y t) ≠ 0) :
    ∃ c > 0, ∃ M > 0, ∀ t θ, θ ∈ Icc (0:ℝ) 1 →
      c ≤ |mean A (e t) (sample (e t) (p t) θ) t| ∧ |mean A (e t) (sample (e t) (p t) θ) t| ≤ M := by
  let g := fun z : ℝ × ℝ => |mean A (e z.2) (sample (e z.2) (p z.2) z.1) z.2|
  let K := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) T
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hne : K.Nonempty := ⟨(0,0),⟨le_rfl,zero_le_one⟩,le_rfl,hT.le⟩
  have hg : ContinuousOn g K := (mean_joint hlr hA he hp her hpr).abs.mono (fun _ h => ⟨h.1,trivial⟩)
  have hpos (z : ℝ × ℝ) (hz : z ∈ K) : 0 < g z := by
    apply abs_pos.mpr
    by_cases heq : sample (e z.2) (p z.2) z.1 = e z.2
    · simpa only [heq,mean_self] using hn z.2
    · have H := hphase z.2 z.1 hz.1 heq
      rw [integral_eq_length_mean] at H
      exact right_ne_zero_of_mul H
  obtain ⟨lo,hlo,hmin⟩ := hK.exists_isMinOn hne hg
  obtain ⟨hi,hhi,hmax⟩ := hK.exists_isMaxOn hne hg
  refine ⟨g lo,hpos lo hlo,g hi,hpos hi hhi,?_⟩
  intro t θ hθ
  have per : Function.Periodic (fun u => g (θ,u)) T := by
    intro u
    simp only [g,ep u,pp u,mean]
    congr 1
    apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le zero_le_one] at hq
    exact hper _ (sample_mem (her u) (sample_mem (her u) (hpr u) hθ) hq) u
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico hT t 0
  have hmem : (θ,t-k•T) ∈ K := ⟨hθ,hk.1,by simpa using hk.2.le⟩
  change g lo ≤ g (θ,t) ∧ g (θ,t) ≤ g hi
  rw [← per.sub_zsmul_eq (x := t) k]
  exact ⟨hmin hmem,hmax hmem⟩
end DiplomPhysical.Pullback.PeriodicPhase
namespace DiplomPhysical.Pullback.PhysicalPhase
open Set FirstJet ThirdCoefficients JointCThree PhysicalRoot PeriodicPhase
open scoped intervalIntegral
theorem positive_integral_bounds {A : ℝ → ℝ → ℝ} {l r T : ℝ} {e p : ℝ → ℝ} (hT : 0 < T) (hlr : l ≤ r)
    (hA : ContinuousOn (Function.uncurry A) (Icc l r ×ˢ univ)) (hper : ∀ y ∈ Icc l r, Function.Periodic (A y) T)
    (he : Continuous e) (hp : Continuous p) (ep : Function.Periodic e T) (pp : Function.Periodic p T)
    (her : ∀ t, e t ∈ Icc l r) (hpr : ∀ t, p t ∈ Icc l r) (hn : ∀ t, A (e t) t ≠ 0)
    (hphase : ∀ t u, u ∈ uIcc (e t) (p t) → u ≠ e t → 0 < ∫ y in e t..u, A y t) :
    ∃ c > 0, ∃ M > 0, ∀ t u, u ∈ uIcc (e t) (p t) → c * |u-e t| ≤ (∫ y in e t..u, A y t) ∧ (∫ y in e t..u, A y t) ≤ M * |u-e t| := by
  obtain ⟨c,hc,M,hM,hb⟩ := uniform_ratio hT hlr hA hper he hp ep pp her hpr hn (fun t θ hθ hne =>
    (hphase t _ (sample_mem left_mem_uIcc right_mem_uIcc hθ) hne).ne')
  refine ⟨c,hc,M,hM,?_⟩
  intro t u hu
  have hnneg : 0 ≤ ∫ y in e t..u, A y t := by
    by_cases h : u = e t
    · simp [h]
    · exact (hphase t u hu h).le
  rw [← segment_eq_uIcc,segment_eq_image_lineMap] at hu
  obtain ⟨θ,hθ,rfl⟩ := hu
  have H := hb t θ hθ
  have hline : AffineMap.lineMap (e t) (p t) θ = sample (e t) (p t) θ := by
    rw [AffineMap.lineMap_apply_ring',sample,add_comm]
  rw [hline] at hnneg ⊢
  rw [← abs_of_nonneg hnneg,integral_eq_length_mean,abs_mul]
  exact ⟨by simpa only [mul_comm] using mul_le_mul_of_nonneg_right H.1 (abs_nonneg (sample (e t) (p t) θ-e t)),
    by simpa only [mul_comm] using mul_le_mul_of_nonneg_right H.2 (abs_nonneg (sample (e t) (p t) θ-e t))⟩
theorem physical_phase_bounds {P : EquationData} {φm φp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} (h : ReducedOnSides P φm φp)
    (hx : ContDiff ℝ 3 P.x0) (hAm : SliceC3 P.Am P.stateLo P.stateHi (leftClosed P.x0))
    (hfm : SliceC3 P.fm P.stateLo P.stateHi (leftClosed P.x0)) (hum : ContDiff ℝ 3 P.um)
    (hAp : SliceC3 P.Ap P.stateLo P.stateHi (rightClosed P.x0))
    (hfp : SliceC3 P.fp P.stateLo P.stateHi (rightClosed P.x0)) (hup : ContDiff ℝ 3 P.up)
    (mper : InterfacePeriodic P P.Am) (pper : InterfacePeriodic P P.Ap)
    (tr : Diplom.Transversality P.Am P.Ap P.x0 φm φp P.T p₀)
    (phase : Diplom.PhaseCondition P.Am P.Ap P.x0 φm φp) :
    let a := fun t => φm (P.x0 t) t
    let b := fun t => φp (P.x0 t) t
    ∃ c > 0, ∃ M > 0, ∀ t u,
      (u ∈ Icc (a t) (p₀ t) → c*(u-a t) ≤ (∫ y in a t..u, P.Am y (P.x0 t) t 0) ∧ (∫ y in a t..u, P.Am y (P.x0 t) t 0) ≤ M*(u-a t)) ∧
      (u ∈ Icc (p₀ t) (b t) → c*(b t-u) ≤ (∫ y in b t..u, P.Ap y (P.x0 t) t 0) ∧ (∫ y in b t..u, P.Ap y (P.x0 t) t 0) ≤ M*(b t-u)) := by
  let a := fun t => φm (P.x0 t) t
  let b := fun t => φp (P.x0 t) t
  have hm t : (P.x0 t,t) ∈ leftClosed P.x0 := ⟨(h.geometry.interface_inside t).1.le,le_rfl⟩
  have hp t : (P.x0 t,t) ∈ rightClosed P.x0 := ⟨le_rfl,(h.geometry.interface_inside t).2.le⟩
  have haP : Function.Periodic a P.T := fun t => by simpa only [a,h.geometry.interface_periodic] using h.periodic_m _ (hm t)
  have hbP : Function.Periodic b P.T := fun t => by simpa only [b,h.geometry.interface_periodic] using h.periodic_p _ (hp t)
  have hi t : p₀ t ∈ Ioo (a t) (b t) := tr.in_interval t
  have pr t : p₀ t ∈ Icc P.stateLo P.stateHi := ⟨(h.range_m _ (hm t)).1.trans (hi t).1.le,(hi t).2.le.trans (h.range_p _ (hp t)).2⟩
  have hc := (physical_root_c3 h hx hAm hfm hum hAp hfp hup mper pper tr).continuous
  let g := fun q : ℝ × ℝ => (q.1,P.x0 q.2,q.2)
  have hg : Continuous g := continuous_fst.prodMk ((hx.continuous.comp continuous_snd).prodMk continuous_snd)
  obtain ⟨c₁,hc₁,M₁,hM₁,H₁⟩ := positive_integral_bounds (A := fun y t => P.Am y (P.x0 t) t 0) h.geometry.period_pos (state_interval_nondegenerate h).le
    (hAm.continuousOn.comp hg.continuousOn (fun q hq => ⟨hq.1,hm q.2⟩)) (fun y hy t => by simpa only [h.geometry.interface_periodic] using mper y hy t)
    (left_trace_c3 h hx hAm hfm hum).continuous hc haP tr.periodic (fun t => h.range_m _ (hm t)) pr (fun t => (h.sign_m _ (hm t)).ne') (by
      intro t u hu hn; rw [uIcc_of_le (hi t).1.le] at hu
      exact phase.1 t u ⟨lt_of_le_of_ne hu.1 hn.symm,hu.2.trans (hi t).2.le⟩)
  obtain ⟨c₂,hc₂,M₂,hM₂,H₂⟩ := positive_integral_bounds (A := fun y t => P.Ap y (P.x0 t) t 0) h.geometry.period_pos (state_interval_nondegenerate h).le
    (hAp.continuousOn.comp hg.continuousOn (fun q hq => ⟨hq.1,hp q.2⟩)) (fun y hy t => by simpa only [h.geometry.interface_periodic] using pper y hy t)
    (right_trace_c3 h hx hAp hfp hup).continuous hc hbP tr.periodic (fun t => h.range_p _ (hp t)) pr (fun t => (h.sign_p _ (hp t)).ne) (by
      intro t u hu hn; rw [uIcc_of_ge (hi t).2.le] at hu
      exact phase.2 t u ⟨(hi t).1.le.trans hu.1,lt_of_le_of_ne hu.2 hn⟩)
  refine ⟨min c₁ c₂,lt_min hc₁ hc₂,max M₁ M₂,lt_of_lt_of_le hM₁ (le_max_left _ _),?_⟩
  intro t u; constructor
  · intro hu
    have H := H₁ t u ((uIcc_of_le (hi t).1.le).symm ▸ hu)
    rw [abs_of_nonneg (sub_nonneg.mpr hu.1)] at H
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.mpr hu.1)).trans H.1,H.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hu.1))⟩
  · intro hu
    have H := H₂ t u ((uIcc_of_ge (hi t).2.le).symm ▸ hu)
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hu.2)] at H
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_nonneg.mpr hu.2)).trans H.1,H.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hu.2))⟩
end DiplomPhysical.Pullback.PhysicalPhase
namespace DiplomPhysical.Pullback.HalfDecay
open Set FirstJet ThirdCoefficients PhysicalRoot PhysicalPhase DiplomEngine.FirstOrderGeneral.Phase
open scoped Topology intervalIntegral
theorem exp_left {f d : ℝ → ℝ} {c : ℝ} (hd : ∀ x ≤ 0, HasDerivAt f (d x) x)
    (hl : ∀ x ≤ 0, c*f x ≤ d x) (x : ℝ) (hx : x ≤ 0) : f x ≤ f 0 * Real.exp (c*x) := by
  let g := fun z => f z * Real.exp (-(c*z))
  have hg (z : ℝ) (hz : z ≤ 0) : HasDerivAt g (d z * Real.exp (-(c*z)) + f z * (Real.exp (-(c*z)) * (-c))) z := by
    simpa [g,Pi.mul_def] using (hd z hz).mul (((hasDerivAt_id z).const_mul c).neg.exp)
  have mono : MonotoneOn g (Iic 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iic 0) (fun z hz => (hg z hz).continuousAt.continuousWithinAt)
    · intro z hz; exact (hg z (show z ∈ Iic (0:ℝ) from interior_subset hz)).differentiableAt.differentiableWithinAt
    · intro z hz
      have hz' : z ∈ Iic (0:ℝ) := interior_subset hz
      rw [(hg z hz').deriv]
      nlinarith [mul_nonneg (sub_nonneg.mpr (hl z hz')) (Real.exp_pos (-(c*z))).le]
  have H := mono (show x ∈ Iic 0 from hx) (show (0:ℝ) ∈ Iic 0 by simp) hx
  change f x * Real.exp (-(c*x)) ≤ f 0 * Real.exp (-(c*0)) at H
  rw [Real.exp_neg,← div_eq_mul_inv,mul_zero,neg_zero,Real.exp_zero,mul_one] at H
  exact (div_le_iff₀ (Real.exp_pos _)).mp H
theorem exp_right {f d : ℝ → ℝ} {c : ℝ} (hd : ∀ x ≥ 0, HasDerivAt f (d x) x)
    (hl : ∀ x ≥ 0, c*(-f x) ≤ d x) (x : ℝ) (hx : 0 ≤ x) : -f x ≤ (-f 0) * Real.exp (-c*x) := by
  have H := exp_left (f := fun z => -f (-z)) (d := fun z => d (-z)) (c := c) (by
    intro z hz
    simpa only [Function.comp_def,Pi.neg_apply,Pi.neg_def,mul_neg_one,neg_neg] using ((hd (-z) (neg_nonneg.mpr hz)).comp z (hasDerivAt_id z).neg).neg)
    (fun z hz => hl (-z) (neg_nonneg.mpr hz)) (-x) (neg_nonpos.mpr hx)
  simpa only [neg_neg,neg_zero,mul_neg,neg_mul] using H
theorem physical_profile_decay {P : EquationData} {φm φp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} (h : ReducedOnSides P φm φp)
    (hx : ContDiff ℝ 3 P.x0) (hAm : SliceC3 P.Am P.stateLo P.stateHi (leftClosed P.x0))
    (hfm : SliceC3 P.fm P.stateLo P.stateHi (leftClosed P.x0)) (hum : ContDiff ℝ 3 P.um)
    (hAp : SliceC3 P.Ap P.stateLo P.stateHi (rightClosed P.x0))
    (hfp : SliceC3 P.fp P.stateLo P.stateHi (rightClosed P.x0)) (hup : ContDiff ℝ 3 P.up)
    (mper : InterfacePeriodic P P.Am) (pper : InterfacePeriodic P P.Ap)
    (tr : Diplom.Transversality P.Am P.Ap P.x0 φm φp P.T p₀) (phase : Diplom.PhaseCondition P.Am P.Ap P.x0 φm φp) :
    ∃ κ > 0, ∀ t (Qm Qp : ℝ → ℝ),
      LeftProfile (fun y => P.Am y (P.x0 t) t 0) (φm (P.x0 t) t) (p₀ t) Qm →
      RightProfile (fun y => P.Ap y (P.x0 t) t 0) (φp (P.x0 t) t) (p₀ t) Qp →
      (∀ ξ ≤ 0, |Qm ξ| ≤ (P.stateHi-P.stateLo)*Real.exp (κ*ξ)) ∧
      (∀ ξ ≥ 0, |Qp ξ| ≤ (P.stateHi-P.stateLo)*Real.exp (-κ*ξ)) := by
  obtain ⟨κ,hκ,_,_,H⟩ := physical_phase_bounds h hx hAm hfm hum hAp hfp hup mper pper tr phase
  refine ⟨κ,hκ,?_⟩
  intro t Qm Qp L R
  let a := φm (P.x0 t) t
  let b := φp (P.x0 t) t
  have hrm := h.range_m (P.x0 t,t) ⟨(h.geometry.interface_inside t).1.le,le_rfl⟩
  have hrp := h.range_p (P.x0 t,t) ⟨le_rfl,(h.geometry.interface_inside t).2.le⟩
  have hi := tr.in_interval t
  have h0m : Qm 0 ≤ P.stateHi-P.stateLo := by linarith [L.match_value,hi.2,hrp.2,hrm.1]
  have h0p : -Qp 0 ≤ P.stateHi-P.stateLo := by linarith [R.match_value,hi.1,hrp.2,hrm.1]
  constructor
  · intro ξ hξ
    have Hm := exp_left (c := κ) L.first_integral (fun z hz => by
      obtain ⟨hp,hu⟩ := L.amplitude z hz
      have hs : a+Qm z ∈ Icc a (p₀ t) := ⟨by linarith, by dsimp [a]; linarith⟩
      simpa [a,Diplom.FF] using ((H t (a+Qm z)).1 hs).1) ξ hξ
    rw [abs_of_pos (L.amplitude ξ hξ).1]
    exact Hm.trans (mul_le_mul_of_nonneg_right h0m (Real.exp_pos _).le)
  · intro ξ hξ
    have Hp := exp_right (c := κ) R.first_integral (fun z hz => by
      obtain ⟨hl,hn⟩ := R.amplitude z hz
      have hs : b+Qp z ∈ Icc (p₀ t) b := ⟨by dsimp [b]; linarith, by linarith⟩
      simpa [b,Diplom.FF] using ((H t (b+Qp z)).2 hs).1) ξ hξ
    rw [abs_of_neg (R.amplitude ξ hξ).2]
    exact Hp.trans (mul_le_mul_of_nonneg_right h0p (Real.exp_pos _).le)
end DiplomPhysical.Pullback.HalfDecay
namespace DiplomPhysical.Pullback.PhysicalProfiles
open Set FirstJet ThirdCoefficients PhysicalRoot HalfDecay DiplomEngine.FirstOrderGeneral.Phase
open scoped Topology intervalIntegral
theorem FF_eq_on_interval {A B : ℝ → ℝ} {l r e u : ℝ} (h : EqOn A B (Icc l r))
    (he : e ∈ Icc l r) (hu : u ∈ Icc l r) : Diplom.FF A e u = Diplom.FF B e u :=
  intervalIntegral.integral_congr (fun _ hy => h (uIcc_subset_Icc he hu hy))
theorem restore_left {A B Q : ℝ → ℝ} {l r e p : ℝ} (h : EqOn A B (Icc l r))
    (he : e ∈ Icc l r) (hp : p ∈ Icc l r) (H : LeftProfile A e p Q) : LeftProfile B e p Q := by
  refine ⟨H.match_value,?_,H.amplitude,H.decay,H.exp_bound⟩
  intro z hz
  obtain ⟨hl,hu⟩ := H.amplitude z hz
  rw [← FF_eq_on_interval h he (show e+Q z ∈ Icc l r from ⟨by linarith [he.1],by linarith [hp.2]⟩)]
  exact H.first_integral z hz
theorem restore_right {A B Q : ℝ → ℝ} {l r e p : ℝ} (h : EqOn A B (Icc l r))
    (he : e ∈ Icc l r) (hp : p ∈ Icc l r) (H : RightProfile A e p Q) : RightProfile B e p Q := by
  refine ⟨H.match_value,?_,H.amplitude,H.decay,H.exp_bound⟩
  intro z hz
  obtain ⟨hl,hu⟩ := H.amplitude z hz
  rw [← FF_eq_on_interval h he (show e+Q z ∈ Icc l r from ⟨by linarith [hp.1],by linarith [he.2]⟩)]
  exact H.first_integral z hz
theorem periodic_matched_decay {P : EquationData} {φm φp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} (h : ReducedOnSides P φm φp)
    (hx : ContDiff ℝ 3 P.x0) (hAm : SliceC3 P.Am P.stateLo P.stateHi (leftClosed P.x0))
    (hfm : SliceC3 P.fm P.stateLo P.stateHi (leftClosed P.x0)) (hum : ContDiff ℝ 3 P.um)
    (hAp : SliceC3 P.Ap P.stateLo P.stateHi (rightClosed P.x0))
    (hfp : SliceC3 P.fp P.stateLo P.stateHi (rightClosed P.x0)) (hup : ContDiff ℝ 3 P.up)
    (mp : InterfacePeriodic P P.Am) (pp : InterfacePeriodic P P.Ap)
    (tr : Diplom.Transversality P.Am P.Ap P.x0 φm φp P.T p₀) (ph : Diplom.PhaseCondition P.Am P.Ap P.x0 φm φp) :
    ∃ Qm Qp : ℝ → ℝ → ℝ, ∃ κ > 0,
      (∀ ξ, Function.Periodic (Qm ξ) P.T) ∧ (∀ ξ, Function.Periodic (Qp ξ) P.T) ∧
      ∀ t, LeftProfile (fun y => P.Am y (P.x0 t) t 0) (φm (P.x0 t) t) (p₀ t) (fun ξ => Qm ξ t) ∧
        RightProfile (fun y => P.Ap y (P.x0 t) t 0) (φp (P.x0 t) t) (p₀ t) (fun ξ => Qp ξ t) ∧
        deriv (fun ξ => Qm ξ t) 0 = deriv (fun ξ => Qp ξ t) 0 ∧
        (∀ ξ ≤ 0, |Qm ξ t| ≤ (P.stateHi-P.stateLo)*Real.exp (κ*ξ)) ∧
        (∀ ξ ≥ 0, |Qp ξ t| ≤ (P.stateHi-P.stateLo)*Real.exp (-κ*ξ)) := by
  let Y := Icc P.stateLo P.stateHi
  let c := fun y : ℝ => (projIcc P.stateLo P.stateHi h.geometry.state_order y : ℝ)
  have cm (y : ℝ) : c y ∈ Y := (projIcc _ _ h.geometry.state_order y).property
  have cc : Continuous c := continuous_subtype_val.comp (continuous_projIcc (h := h.geometry.state_order))
  let A := fun (B : Coeff) t y => B y (P.x0 t) t 0
  let E := fun (B : Coeff) t y => A B t (c y)
  have agree (B : Coeff) (t : ℝ) : EqOn (E B t) (A B t) Y := fun y hy => by simp only [E,c,projIcc_of_mem h.geometry.state_order hy]
  have per (B : Coeff) (hB : InterfacePeriodic P B) (t : ℝ) : E B (t+P.T) = E B t := by
    funext y; simpa only [E,A,h.geometry.interface_periodic] using hB (c y) (cm y) t
  let a := fun t => φm (P.x0 t) t
  let b := fun t => φp (P.x0 t) t
  have hm t : (P.x0 t,t) ∈ leftClosed P.x0 := ⟨(h.geometry.interface_inside t).1.le,le_rfl⟩
  have hp t : (P.x0 t,t) ∈ rightClosed P.x0 := ⟨le_rfl,(h.geometry.interface_inside t).2.le⟩
  have ar t : a t ∈ Y := h.range_m _ (hm t)
  have br t : b t ∈ Y := h.range_p _ (hp t)
  have hi t : p₀ t ∈ Ioo (a t) (b t) := tr.in_interval t
  have pr t : p₀ t ∈ Y := ⟨(ar t).1.trans (hi t).1.le,(hi t).2.le.trans (br t).2⟩
  have ap : Function.Periodic a P.T := fun t => by simpa only [a,h.geometry.interface_periodic] using h.periodic_m _ (hm t)
  have bp : Function.Periodic b P.T := fun t => by simpa only [b,h.geometry.interface_periodic] using h.periodic_p _ (hp t)
  let Qm := fun ξ t => selectLeftProfile (E P.Am t) (a t) (p₀ t) ξ
  let Qp := fun ξ t => selectRightProfile (E P.Ap t) (b t) (p₀ t) ξ
  have ce (B : Coeff) (D : Set (ℝ × ℝ)) (hB : SliceC3 B P.stateLo P.stateHi D) (t : ℝ) (hh : (P.x0 t,t) ∈ D) : Continuous (E B t) :=
    hB.continuousOn.comp_continuous (f := fun y => (c y,P.x0 t,t)) (cc.prodMk continuous_const) (fun y => ⟨cm y,hh⟩)
  obtain ⟨κ,hκ,dec⟩ := physical_profile_decay h hx hAm hfm hum hAp hfp hup mp pp tr ph
  refine ⟨Qm,Qp,κ,hκ,fun ξ t => ?_,fun ξ t => ?_,?_⟩
  · simp only [Qm,per P.Am mp,ap t,tr.periodic]
  · simp only [Qp,per P.Ap pp,bp t,tr.periodic]
  intro t
  have L : LeftProfile (A P.Am t) (a t) (p₀ t) (fun ξ => Qm ξ t) := by
    apply restore_left (agree P.Am t) (ar t) (pr t)
    apply selectLeftProfile_spec
    apply leftProfile_exists _ _ _ (ce _ _ hAm t (hm t)) (hi t).1
    · rw [agree P.Am t (ar t)]; exact h.sign_m _ (hm t)
    · intro u hu
      rw [FF_eq_on_interval (agree P.Am t) (ar t) (show u ∈ Y from ⟨(ar t).1.trans hu.1.le,hu.2.trans (pr t).2⟩)]
      exact ph.1 t u ⟨hu.1,hu.2.trans (hi t).2.le⟩
  have R : RightProfile (A P.Ap t) (b t) (p₀ t) (fun ξ => Qp ξ t) := by
    apply restore_right (agree P.Ap t) (br t) (pr t)
    apply selectRightProfile_spec
    apply rightProfile_exists _ _ _ (ce _ _ hAp t (hp t)) (hi t).2
    · rw [agree P.Ap t (br t)]; exact h.sign_p _ (hp t)
    · intro u hu
      rw [FF_eq_on_interval (agree P.Ap t) (br t) (show u ∈ Y from ⟨(pr t).1.trans hu.1,hu.2.le.trans (br t).2⟩)]
      exact ph.2 t u ⟨(hi t).1.le.trans hu.1,hu.2⟩
  refine ⟨L,R,?_,dec t _ _ L R⟩
  have hl : a t + Qm 0 t = p₀ t := by linarith [L.match_value]
  have hr : b t + Qp 0 t = p₀ t := by linarith [R.match_value]
  rw [(L.first_integral 0 le_rfl).deriv,(R.first_integral 0 le_rfl).deriv,hl,hr]
  exact (sub_eq_zero.mp (tr.root t)).symm
end DiplomPhysical.Pullback.PhysicalProfiles
namespace DiplomPhysical.Pullback.PhysicalHalfLayer
open Set Filter MeasureTheory FirstJet ThirdCoefficients PhysicalRoot PhysicalProfiles DiplomEngine.FirstOrderGeneral.Phase
open scoped Topology intervalIntegral
theorem second_order_on_open {A Q : ℝ → ℝ} {l r e : ℝ} {D : Set ℝ}
    (hc : ContinuousOn A (Icc l r)) (he : e ∈ Icc l r) (ho : IsOpen D)
    (hr : ∀ z ∈ D, e + Q z ∈ Icc l r) (hd : ∀ z ∈ D, HasDerivAt Q (Diplom.FF A e (e+Q z)) z)
    (z : ℝ) (hz : z ∈ D) : HasDerivAt (deriv Q) (A (e+Q z)*deriv Q z) z := by
  have hval := hr z hz
  let _ : Fact (e+Q z ∈ Icc l r) := ⟨hval⟩
  have hf : HasDerivWithinAt (Diplom.FF A e) (A (e+Q z)) (Icc l r) (e+Q z) :=
    intervalIntegral.integral_hasDerivWithinAt_right ((hc.mono (uIcc_subset_Icc he hval)).intervalIntegrable)
      (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc _) (hc _ hval)
  have hv : ∀ᶠ y in 𝓝 z, y ∈ D := ho.mem_nhds hz
  have H := hf.comp_hasDerivAt z ((hd z hz).const_add e) (hv.mono (fun y hy => hr y hy))
  have eqd : deriv Q =ᶠ[𝓝 z] (fun y => Diplom.FF A e (e+Q y)) := hv.mono (fun y hy => (hd y hy).deriv)
  rw [(hd z hz).deriv]
  exact H.congr_of_eventuallyEq eqd
theorem half_pair_of_first_integrals {Am Ap Qm Qp : ℝ → ℝ} {l r a b p : ℝ}
    (cm : ContinuousOn Am (Icc l r)) (cp : ContinuousOn Ap (Icc l r))
    (ar : a ∈ Icc l r) (br : b ∈ Icc l r) (pr : p ∈ Icc l r)
    (L : LeftProfile Am a p Qm) (R : RightProfile Ap b p Qp) (hd : deriv Qm 0 = deriv Qp 0) :
    HalfLayerPairAt Am Ap a b p Qm Qp := by
  have dm := (L.first_integral 0 le_rfl).differentiableAt.hasDerivAt
  have dp := (R.first_integral 0 le_rfl).differentiableAt.hasDerivAt
  refine ⟨fun z hz => (L.first_integral z hz).continuousAt.continuousWithinAt,
    fun z hz => (R.first_integral z hz).continuousAt.continuousWithinAt,
    fun z hz => (L.first_integral z hz.le).differentiableAt.hasDerivAt,
    fun z hz => (R.first_integral z hz.le).differentiableAt.hasDerivAt,?_,?_,
    dm.differentiableAt.differentiableWithinAt.hasDerivWithinAt,
    dp.differentiableAt.differentiableWithinAt.hasDerivWithinAt,by linarith [L.match_value],by linarith [R.match_value],?_,L.decay,R.decay,?_,?_⟩
  · apply second_order_on_open cm ar (isOpen_Iio (a := (0:ℝ))) _ (fun z hz => L.first_integral z hz.le)
    intro z hz; obtain ⟨h1,h2⟩ := L.amplitude z hz.le
    exact ⟨by linarith [ar.1],by linarith [pr.2]⟩
  · apply second_order_on_open cp br (isOpen_Ioi (a := (0:ℝ))) _ (fun z hz => R.first_integral z hz.le)
    intro z hz; obtain ⟨h1,h2⟩ := R.amplitude z hz.le
    exact ⟨by linarith [pr.1],by linarith [br.2]⟩
  · rw [dm.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0),dp.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)]
    exact hd
  · obtain ⟨C,k,hC,hk,hb⟩ := L.exp_bound; exact ⟨C,hC,k,hk,hb⟩
  · obtain ⟨C,k,hC,hk,hb⟩ := R.exp_bound; exact ⟨C,hC,k,hk,hb⟩
theorem periodic_half_pairs {P : EquationData} {φm φp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} (h : ReducedOnSides P φm φp)
    (hx : ContDiff ℝ 3 P.x0) (hAm : SliceC3 P.Am P.stateLo P.stateHi (leftClosed P.x0))
    (hfm : SliceC3 P.fm P.stateLo P.stateHi (leftClosed P.x0)) (hum : ContDiff ℝ 3 P.um)
    (hAp : SliceC3 P.Ap P.stateLo P.stateHi (rightClosed P.x0))
    (hfp : SliceC3 P.fp P.stateLo P.stateHi (rightClosed P.x0)) (hup : ContDiff ℝ 3 P.up)
    (mp : InterfacePeriodic P P.Am) (pp : InterfacePeriodic P P.Ap)
    (tr : Diplom.Transversality P.Am P.Ap P.x0 φm φp P.T p₀) (ph : Diplom.PhaseCondition P.Am P.Ap P.x0 φm φp) :
    ∃ Qm Qp : ℝ → ℝ → ℝ, ∃ κ > 0,
      (∀ ξ, Function.Periodic (Qm ξ) P.T) ∧ (∀ ξ, Function.Periodic (Qp ξ) P.T) ∧
      ∀ t, LeftProfile (fun y => P.Am y (P.x0 t) t 0) (φm (P.x0 t) t) (p₀ t) (fun ξ => Qm ξ t) ∧
        RightProfile (fun y => P.Ap y (P.x0 t) t 0) (φp (P.x0 t) t) (p₀ t) (fun ξ => Qp ξ t) ∧
        HalfLayerPairAt (fun y => P.Am y (P.x0 t) t 0) (fun y => P.Ap y (P.x0 t) t 0)
          (φm (P.x0 t) t) (φp (P.x0 t) t) (p₀ t) (fun ξ => Qm ξ t) (fun ξ => Qp ξ t) ∧
        (∀ ξ ≤ 0, |Qm ξ t| ≤ (P.stateHi-P.stateLo)*Real.exp (κ*ξ)) ∧
        (∀ ξ ≥ 0, |Qp ξ t| ≤ (P.stateHi-P.stateLo)*Real.exp (-κ*ξ)) := by
  obtain ⟨Qm,Qp,κ,hκ,hm,hp,H⟩ := periodic_matched_decay h hx hAm hfm hum hAp hfp hup mp pp tr ph
  refine ⟨Qm,Qp,κ,hκ,hm,hp,?_⟩
  intro t
  obtain ⟨L,R,hd,hbm,hbp⟩ := H t
  have ml : (P.x0 t,t) ∈ leftClosed P.x0 := ⟨(h.geometry.interface_inside t).1.le,le_rfl⟩
  have mr : (P.x0 t,t) ∈ rightClosed P.x0 := ⟨le_rfl,(h.geometry.interface_inside t).2.le⟩
  have ar := h.range_m _ ml
  have br := h.range_p _ mr
  have pr : p₀ t ∈ Icc P.stateLo P.stateHi := ⟨ar.1.trans (tr.in_interval t).1.le,(tr.in_interval t).2.le.trans br.2⟩
  refine ⟨L,R,half_pair_of_first_integrals ?_ ?_ ar br pr L R hd,hbm,hbp⟩
  · exact hAm.continuousOn.comp (f := fun y => (y,P.x0 t,t)) (continuousOn_id.prodMk continuousOn_const) (fun _ hy => ⟨hy,ml⟩)
  · exact hAp.continuousOn.comp (f := fun y => (y,P.x0 t,t)) (continuousOn_id.prodMk continuousOn_const) (fun _ hy => ⟨hy,mr⟩)
end DiplomPhysical.Pullback.PhysicalHalfLayer
namespace DiplomPhysical.Pullback.FiniteLayerTime
open Set Filter ParameterDerivativeContract FirstJet JointVariation JointCOne MatchingIntegral PhysicalRoot ThirdCoefficients JointCThree DiplomEngine.FirstOrderGeneral.Phase
open scoped Topology intervalIntegral ContDiff
theorem finite_segment_c1 {Q A : ℝ → ℝ → ℝ} {e p : ℝ → ℝ} {l r X : ℝ} (hlr : l < r)
    (hA : ContDiffOn ℝ 3 (Function.uncurry A) (Icc l r ×ˢ univ)) (he : ContDiff ℝ 3 e) (hp : ContDiff ℝ 3 p)
    (her : ∀ t, e t ∈ Icc l r) (hi : ∀ t, Q 0 t + e t = p t)
    (hr : ∀ t s, s ∈ spatialInterval → e t + Q (X*s) t ∈ Icc l r)
    (hd : ∀ t s, s ∈ spatialInterval → HasDerivAt (fun z => Q z t) (Diplom.FF (fun y => A y t) (e t) (e t + Q (X*s) t)) (X*s)) :
    ContDiffOn ℝ 1 (fun z : ℝ × ℝ => Q (X*z.1) z.2) strip := by
  let U := fun s t => e t + Q (X*s) t
  let F := fun (_s y t : ℝ) => X * Diplom.FF (fun v => A v t) (e t) y
  have hI := moving_integral hlr hA he her
  have hF : ContDiffOn ℝ 1 (fun q : Point => F q.1 q.2.1 q.2.2) (prism l r) :=
    contDiffOn_const.mul ((hI.of_le (by norm_num : (1:ℕ∞ω) ≤ 3)).comp
      (f := fun q : Point => (q.2.2,q.2.1)) (contDiff_snd.snd.prodMk contDiff_snd.fst).contDiffOn (fun _ h => ⟨trivial,h.2.1⟩))
  have hODE (s t : ℝ) (hs : s ∈ spatialInterval) : HasDerivAt (fun z => U z t) (F s (U s t) t) s := by
    simpa [U,F,Function.comp_def,mul_comm] using
      (((hd t s hs).comp s ((hasDerivAt_id s).const_mul X)).const_add (e t))
  have fam : LocalFamily F (fieldDirection F l r (0,1,0)) (fieldDirection F l r (0,0,1)) U p (deriv p) l r := by
    intro t₀
    refine ⟨1,one_pos,hypotheses_of_field_c1 hlr one_pos (fun t s hs => (hODE s t hs).continuousAt.continuousWithinAt)
      (fun t s hs => hODE s t (Ioo_subset_Icc_self hs)) hr ?_ ((hp.differentiable (by norm_num) t₀).hasDerivAt) ?_⟩
    · intro t; simpa only [U,mul_zero,add_comm] using hi t
    · intro q hq; exact hF q ⟨hq.1,hq.2.1,trivial⟩
  have hU := pullback_c1 fam (hp.continuous_deriv (by norm_num))
  apply (hU.sub ((he.of_le (by norm_num : (1:ℕ∞ω) ≤ 3)).comp contDiff_snd).contDiffOn).congr
  intro q _; change Q (X*q.1) q.2 = (e q.2 + Q (X*q.1) q.2) - e q.2; ring
theorem physical_segments_c1 {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} (h : ReducedOnSides P φm φp)
    (hx : ContDiff ℝ 3 P.x0) (hAm : SliceC3 P.Am P.stateLo P.stateHi (leftClosed P.x0))
    (hfm : SliceC3 P.fm P.stateLo P.stateHi (leftClosed P.x0)) (hum : ContDiff ℝ 3 P.um)
    (hAp : SliceC3 P.Ap P.stateLo P.stateHi (rightClosed P.x0))
    (hfp : SliceC3 P.fp P.stateLo P.stateHi (rightClosed P.x0)) (hup : ContDiff ℝ 3 P.up)
    (mp : InterfacePeriodic P P.Am) (pp : InterfacePeriodic P P.Ap)
    (tr : Diplom.Transversality P.Am P.Ap P.x0 φm φp P.T p₀)
    (L : ∀ t, LeftProfile (fun y => P.Am y (P.x0 t) t 0) (φm (P.x0 t) t) (p₀ t) (fun ξ => Qm ξ t))
    (R : ∀ t, RightProfile (fun y => P.Ap y (P.x0 t) t 0) (φp (P.x0 t) t) (p₀ t) (fun ξ => Qp ξ t)) :
    (∀ X ≤ 0, ContDiffOn ℝ 1 (fun z : ℝ × ℝ => Qm (X*z.1) z.2) strip) ∧
    (∀ X ≥ 0, ContDiffOn ℝ 1 (fun z : ℝ × ℝ => Qp (X*z.1) z.2) strip) := by
  have ml t : (P.x0 t,t) ∈ leftClosed P.x0 := ⟨(h.geometry.interface_inside t).1.le,le_rfl⟩
  have mr t : (P.x0 t,t) ∈ rightClosed P.x0 := ⟨le_rfl,(h.geometry.interface_inside t).2.le⟩
  have hroot := physical_root_c3 h hx hAm hfm hum hAp hfp hup mp pp tr
  have pr t : p₀ t ∈ Icc P.stateLo P.stateHi := ⟨(h.range_m _ (ml t)).1.trans (tr.in_interval t).1.le,(tr.in_interval t).2.le.trans (h.range_p _ (mr t)).2⟩
  let g := fun z : ℝ × ℝ => (z.1,P.x0 z.2,z.2)
  have hg : ContDiff ℝ 3 g := contDiff_fst.prodMk ((hx.comp contDiff_snd).prodMk contDiff_snd)
  constructor
  · intro X hX
    apply finite_segment_c1 (A := fun y t => P.Am y (P.x0 t) t 0) (state_interval_nondegenerate h)
      (hAm.comp hg.contDiffOn (fun z hz => ⟨hz.1,ml z.2⟩)) (left_trace_c3 h hx hAm hfm hum) hroot (fun t => h.range_m _ (ml t)) (fun t => (L t).match_value)
    · intro t s hs
      obtain ⟨hl,hu⟩ := (L t).amplitude (X*s) (mul_nonpos_of_nonpos_of_nonneg hX hs.1)
      exact ⟨by linarith [(h.range_m _ (ml t)).1],by linarith [(pr t).2]⟩
    · intro t s hs; exact (L t).first_integral _ (mul_nonpos_of_nonpos_of_nonneg hX hs.1)
  · intro X hX
    apply finite_segment_c1 (A := fun y t => P.Ap y (P.x0 t) t 0) (state_interval_nondegenerate h)
      (hAp.comp hg.contDiffOn (fun z hz => ⟨hz.1,mr z.2⟩)) (right_trace_c3 h hx hAp hfp hup) hroot (fun t => h.range_p _ (mr t)) (fun t => (R t).match_value)
    · intro t s hs
      obtain ⟨hl,hu⟩ := (R t).amplitude (X*s) (mul_nonneg hX hs.1)
      exact ⟨by linarith [(pr t).1],by linarith [(h.range_p _ (mr t)).2]⟩
    · intro t s hs; exact (R t).first_integral _ (mul_nonneg hX hs.1)
theorem endpoint_time_c1 {Q : ℝ → ℝ → ℝ} {X : ℝ} (hc : ContDiffOn ℝ 1 (fun z : ℝ × ℝ => Q (X*z.1) z.2) strip) : ContDiff ℝ 1 (Q X) := by
  apply contDiffOn_univ.mp
  have hh := hc.comp (f := fun t : ℝ => ((1:ℝ),t)) (contDiff_const.prodMk contDiff_id).contDiffOn (s := univ) (fun _ _ => ⟨⟨zero_le_one,le_rfl⟩,trivial⟩)
  simpa only [Function.comp_def,mul_one] using hh
end DiplomPhysical.Pullback.FiniteLayerTime
namespace DiplomPhysical.Pullback.LayerTimeLaw
open Set Filter ParameterDerivativeContract FirstJet JointVariation FiniteLayerTime MatchingIntegral
open scoped Topology intervalIntegral ContDiff
theorem actual_variation_law {F Fy Ft : ℝ → ℝ → ℝ → ℝ} {ψ : ℝ → ℝ → ℝ} {b : ℝ → ℝ} {t σ ρ l r d : ℝ}
    (H : Hypotheses F Fy Ft ψ b t σ ρ l r d) :
    deriv (ψ 0) t = d ∧ ∀ s ∈ spatialInterval,
      HasDerivWithinAt (fun z => deriv (ψ z) t) (Fy s (ψ s t) t * deriv (ψ s) t + Ft s (ψ s t) t) spatialInterval s := by
  let w := variationalSolution Fy Ft ψ t d
  have eqw (s : ℝ) (hs : s ∈ spatialInterval) : deriv (ψ s) t = w s := (Averages.c3_of_hypotheses H s hs).deriv
  have hc := c1_variational_of_hypotheses H
  refine ⟨(eqw 0 ⟨le_rfl,zero_le_one⟩).trans hc.2.2.2.1,?_⟩
  intro s hs
  rw [eqw s hs]
  exact (hc.2.2.2.2.1 s hs).congr eqw (eqw s hs)
theorem segment_time_law {Q A : ℝ → ℝ → ℝ} {e p : ℝ → ℝ} {l r X : ℝ} (hlr : l < r)
    (hA : ContDiffOn ℝ 3 (Function.uncurry A) (Icc l r ×ˢ univ)) (he : ContDiff ℝ 3 e) (hp : ContDiff ℝ 3 p)
    (her : ∀ t, e t ∈ Icc l r) (hi : ∀ t, Q 0 t + e t = p t)
    (hr : ∀ t s, s ∈ spatialInterval → e t + Q (X*s) t ∈ Icc l r)
    (hd : ∀ t s, s ∈ spatialInterval → HasDerivAt (fun z => Q z t) (Diplom.FF (fun y => A y t) (e t) (e t + Q (X*s) t)) (X*s)) :
    let F := fun (_s y t : ℝ) => X * Diplom.FF (fun v => A v t) (e t) y
    let B := fieldDirection F l r (0,1,0)
    let D := fieldDirection F l r (0,0,1)
    ∀ t, deriv (Q 0) t = deriv p t - deriv e t ∧ ∀ s ∈ spatialInterval,
      let U := e t + Q (X*s) t
      HasDerivWithinAt (fun z => deriv (Q (X*z)) t)
        (B s U t * deriv (Q (X*s)) t + (B s U t - B s (e t) t) * deriv e t + (D s U t - D s (e t) t)) spatialInterval s := by
  let U := fun s t => e t + Q (X*s) t
  let F := fun (_s y t : ℝ) => X * Diplom.FF (fun v => A v t) (e t) y
  let B := fieldDirection F l r (0,1,0)
  let D := fieldDirection F l r (0,0,1)
  have hI := moving_integral hlr hA he her
  have hF : ContDiffOn ℝ 1 (fun q : Point => F q.1 q.2.1 q.2.2) (prism l r) :=
    contDiffOn_const.mul ((hI.of_le (by norm_num : (1:ℕ∞ω) ≤ 3)).comp
      (f := fun q : Point => (q.2.2,q.2.1)) (contDiff_snd.snd.prodMk contDiff_snd.fst).contDiffOn (fun _ h => ⟨trivial,h.2.1⟩))
  have hODE (s t : ℝ) (hs : s ∈ spatialInterval) : HasDerivAt (fun z => U z t) (F s (U s t) t) s := by
    simpa [U,F,Function.comp_def,mul_comm] using (((hd t s hs).comp s ((hasDerivAt_id s).const_mul X)).const_add (e t))
  dsimp only
  intro t
  have de := (he.differentiable (by norm_num) t).hasDerivAt
  have HU : Hypotheses F B D U p t 1 1 l r (deriv p t) := hypotheses_of_field_c1 hlr one_pos
    (fun t s hs => (hODE s t hs).continuousAt.continuousWithinAt) (fun t s hs => hODE s t (Ioo_subset_Icc_self hs)) hr
    (fun t => by simpa only [U,mul_zero,add_comm] using hi t) ((hp.differentiable (by norm_num) t).hasDerivAt) (fun q hq => hF _ ⟨hq.1,hq.2.1,trivial⟩)
  have HE : Hypotheses F B D (fun _ => e) e t 1 1 l r (deriv e t) := hypotheses_of_field_c1 hlr one_pos
    (fun _ => continuousOn_const) (fun t s _ => by simpa [F,Diplom.FF] using hasDerivAt_const s (e t))
    (fun t _ _ => her t) (fun _ => rfl) de (fun q hq => hF _ ⟨hq.1,hq.2.1,trivial⟩)
  have heq (s : ℝ) (hs : s ∈ spatialInterval) : deriv (Q (X*s)) t = deriv (U s) t - deriv e t := by
    have du := Averages.c3_of_hypotheses HU s hs
    have hh := du.differentiableAt.hasDerivAt.sub de
    have eqf : U s - e = Q (X*s) := funext (fun z => by simp [U])
    rw [eqf] at hh; exact hh.deriv
  have vU := actual_variation_law HU
  have vE := actual_variation_law HE
  refine ⟨?_,?_⟩
  · have h0 := heq 0 ⟨le_rfl,zero_le_one⟩; simpa only [mul_zero,vU.1] using h0
  · intro s hs
    have H := (vU.2 s hs).sub (vE.2 s hs)
    have H' := H.congr (f₁ := fun z => deriv (Q (X*z)) t) heq (heq s hs)
    convert! H' using 1
    change B s (U s t) t * deriv (Q (X*s)) t + (B s (U s t) t - B s (e t) t) * deriv e t + (D s (U s t) t - D s (e t) t) = _
    rw [heq s hs]; ring
def SegmentLaw (Q A : ℝ → ℝ → ℝ) (e p : ℝ → ℝ) (l r X : ℝ) : Prop :=
    let F := fun (_s y t : ℝ) => X * Diplom.FF (fun v => A v t) (e t) y
    let B := fieldDirection F l r (0,1,0)
    let D := fieldDirection F l r (0,0,1)
    ∀ t, deriv (Q 0) t = deriv p t - deriv e t ∧ ∀ s ∈ spatialInterval,
      let U := e t + Q (X*s) t
      HasDerivWithinAt (fun z => deriv (Q (X*z)) t)
        (B s U t * deriv (Q (X*s)) t + (B s U t - B s (e t) t) * deriv e t + (D s U t - D s (e t) t)) spatialInterval s
open ThirdCoefficients PhysicalRoot JointCThree DiplomEngine.FirstOrderGeneral.Phase
theorem physical_time_laws {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} (h : ReducedOnSides P φm φp)
    (hx : ContDiff ℝ 3 P.x0) (hAm : SliceC3 P.Am P.stateLo P.stateHi (leftClosed P.x0))
    (hfm : SliceC3 P.fm P.stateLo P.stateHi (leftClosed P.x0)) (hum : ContDiff ℝ 3 P.um)
    (hAp : SliceC3 P.Ap P.stateLo P.stateHi (rightClosed P.x0))
    (hfp : SliceC3 P.fp P.stateLo P.stateHi (rightClosed P.x0)) (hup : ContDiff ℝ 3 P.up)
    (mp : InterfacePeriodic P P.Am) (pp : InterfacePeriodic P P.Ap)
    (tr : Diplom.Transversality P.Am P.Ap P.x0 φm φp P.T p₀)
    (L : ∀ t, LeftProfile (fun y => P.Am y (P.x0 t) t 0) (φm (P.x0 t) t) (p₀ t) (fun ξ => Qm ξ t))
    (R : ∀ t, RightProfile (fun y => P.Ap y (P.x0 t) t 0) (φp (P.x0 t) t) (p₀ t) (fun ξ => Qp ξ t)) :
    (∀ X ≤ 0, SegmentLaw Qm (fun y t => P.Am y (P.x0 t) t 0) (fun t => φm (P.x0 t) t) p₀ P.stateLo P.stateHi X) ∧
    (∀ X ≥ 0, SegmentLaw Qp (fun y t => P.Ap y (P.x0 t) t 0) (fun t => φp (P.x0 t) t) p₀ P.stateLo P.stateHi X) := by
  have ml t : (P.x0 t,t) ∈ leftClosed P.x0 := ⟨(h.geometry.interface_inside t).1.le,le_rfl⟩
  have mr t : (P.x0 t,t) ∈ rightClosed P.x0 := ⟨le_rfl,(h.geometry.interface_inside t).2.le⟩
  have hroot := physical_root_c3 h hx hAm hfm hum hAp hfp hup mp pp tr
  have pr t : p₀ t ∈ Icc P.stateLo P.stateHi := ⟨(h.range_m _ (ml t)).1.trans (tr.in_interval t).1.le,(tr.in_interval t).2.le.trans (h.range_p _ (mr t)).2⟩
  let g := fun z : ℝ × ℝ => (z.1,P.x0 z.2,z.2)
  have hg : ContDiff ℝ 3 g := contDiff_fst.prodMk ((hx.comp contDiff_snd).prodMk contDiff_snd)
  constructor
  · intro X hX
    apply segment_time_law (A := fun y t => P.Am y (P.x0 t) t 0) (state_interval_nondegenerate h)
      (hAm.comp hg.contDiffOn (fun z hz => ⟨hz.1,ml z.2⟩)) (left_trace_c3 h hx hAm hfm hum) hroot (fun t => h.range_m _ (ml t)) (fun t => (L t).match_value)
    · intro t s hs
      obtain ⟨hl,hu⟩ := (L t).amplitude (X*s) (mul_nonpos_of_nonpos_of_nonneg hX hs.1)
      exact ⟨by linarith [(h.range_m _ (ml t)).1],by linarith [(pr t).2]⟩
    · intro t s hs; exact (L t).first_integral _ (mul_nonpos_of_nonpos_of_nonneg hX hs.1)
  · intro X hX
    apply segment_time_law (A := fun y t => P.Ap y (P.x0 t) t 0) (state_interval_nondegenerate h)
      (hAp.comp hg.contDiffOn (fun z hz => ⟨hz.1,mr z.2⟩)) (right_trace_c3 h hx hAp hfp hup) hroot (fun t => h.range_p _ (mr t)) (fun t => (R t).match_value)
    · intro t s hs
      obtain ⟨hl,hu⟩ := (R t).amplitude (X*s) (mul_nonneg hX hs.1)
      exact ⟨by linarith [(pr t).1],by linarith [(h.range_p _ (mr t)).2]⟩
    · intro t s hs; exact (R t).first_integral _ (mul_nonneg hX hs.1)
end DiplomPhysical.Pullback.LayerTimeLaw
namespace DiplomPhysical.Pullback.NativeLayerLaw
open Set Filter MeasureTheory ParameterDerivativeContract FirstJet MatchingIntegral LayerTimeLaw
open scoped Topology intervalIntegral ContDiff
noncomputable def field (A : ℝ → ℝ → ℝ) (e : ℝ → ℝ) (X _s y t : ℝ) := X * Diplom.FF (fun v => A v t) (e t) y
theorem directions {A : ℝ → ℝ → ℝ} {e : ℝ → ℝ} {l r : ℝ} (hl : l < r)
    (hA : ContDiffOn ℝ 3 (Function.uncurry A) (Icc l r ×ˢ univ)) (he : ContDiff ℝ 3 e) (hr : ∀ t, e t ∈ Icc l r)
    (X s y t : ℝ) (hs : s ∈ spatialInterval) (hy : y ∈ Icc l r) :
    fieldDirection (field A e X) l r (0,1,0) s y t = X*A y t ∧
    fieldDirection (field A e X) l r (0,0,1) s y t = X*deriv (fun z => Diplom.FF (fun v => A v z) (e z) y) t := by
  have hI := moving_integral hl hA he hr
  have h1 := hI.of_le (by norm_num : (1:ℕ∞ω) ≤ 3)
  have hF : ContDiffOn ℝ 1 (fun q : Point => field A e X q.1 q.2.1 q.2.2) (prism l r) :=
    contDiffOn_const.mul (h1.comp (f := fun q : Point => (q.2.2,q.2.1)) (contDiff_snd.snd.prodMk contDiff_snd.fst).contDiffOn (fun _ h => ⟨trivial,h.2.1⟩))
  have H := (hF.differentiableOn one_ne_zero (s,y,t) ⟨hs,hy,trivial⟩).hasFDerivWithinAt
  have hc : ContinuousOn (fun v => A v t) (Icc l r) := hA.continuousOn.comp (f := fun v => (v,t)) (continuousOn_id.prodMk continuousOn_const) (fun _ h => ⟨h,trivial⟩)
  let _ : Fact (y ∈ Icc l r) := ⟨hy⟩
  have hprim : HasDerivWithinAt (Diplom.FF (fun v => A v t) (e t)) (A y t) (Icc l r) y :=
    intervalIntegral.integral_hasDerivWithinAt_right ((hc.mono (uIcc_subset_Icc (hr t) hy)).intervalIntegrable) (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc _) (hc _ hy)
  constructor
  · have hp : HasDerivAt (fun z : ℝ => (s,z,t)) (0,1,0) y := (hasDerivAt_const y s).prodMk ((hasDerivAt_id y).prodMk (hasDerivAt_const y t))
    have mm : MapsTo (fun z : ℝ => (s,z,t)) (Icc l r) (prism l r) := fun _ hz => ⟨hs,hz,trivial⟩
    have hB : HasDerivWithinAt (fun z => field A e X s z t) (fieldDirection (field A e X) l r (0,1,0) s y t) (Icc l r) y := H.comp_hasDerivWithinAt_of_eq (l := fun q : Point => field A e X q.1 q.2.1 q.2.2) y hp.hasDerivWithinAt mm rfl
    exact (hB.derivWithin (uniqueDiffOn_Icc hl y hy)).symm.trans ((hprim.const_mul X).derivWithin (uniqueDiffOn_Icc hl y hy))
  · have hp : HasDerivAt (fun z : ℝ => (s,y,z)) (0,0,1) t := (hasDerivAt_const t s).prodMk ((hasDerivAt_const t y).prodMk (hasDerivAt_id t))
    have mm (z : ℝ) : (s,y,z) ∈ prism l r := ⟨hs,hy,trivial⟩
    have ht : ContDiff ℝ 1 (fun z => Diplom.FF (fun v => A v z) (e z) y) := contDiffOn_univ.mp (h1.comp (f := fun z : ℝ => (z,y)) (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ _ => ⟨trivial,hy⟩))
    have hD : HasDerivAt (fun z => field A e X s y z) (fieldDirection (field A e X) l r (0,0,1) s y t) t := H.comp_hasDerivAt_of_eq (l := fun q : Point => field A e X q.1 q.2.1 q.2.2) t hp (Eventually.of_forall mm) rfl
    exact hD.deriv.symm.trans ((((ht.differentiable one_ne_zero t).hasDerivAt).const_mul X).deriv)
theorem fixed_difference {A : ℝ → ℝ → ℝ} {e : ℝ → ℝ} {l r : ℝ} (hl : l < r)
    (hA : ContDiffOn ℝ 3 (Function.uncurry A) (Icc l r ×ˢ univ)) (he : ContDiff ℝ 3 e) (hr : ∀ t, e t ∈ Icc l r)
    {u v : ℝ} (hu : u ∈ Icc l r) (hv : v ∈ Icc l r) (t : ℝ) :
    deriv (fun z => Diplom.FF (fun y => A y z) (e z) u) t - deriv (fun z => Diplom.FF (fun y => A y z) (e z) v) t =
      deriv (fun z => Diplom.FF (fun y => A y z) v u) t := by
  let f := fun w z => Diplom.FF (fun y => A y z) (e z) w
  have ht (w : ℝ) (hw : w ∈ Icc l r) : ContDiff ℝ 3 (f w) := contDiffOn_univ.mp ((moving_integral hl hA he hr).comp
    (f := fun z : ℝ => (z,w)) (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ _ => ⟨trivial,hw⟩))
  have hh := (((ht u hu).differentiable (by norm_num) t).hasDerivAt).sub (((ht v hv).differentiable (by norm_num) t).hasDerivAt)
  have eqf : f u - f v = (fun z => Diplom.FF (fun y => A y z) v u) := by
    funext z
    have hc : ContinuousOn (fun y => A y z) (Icc l r) := hA.continuousOn.comp (f := fun y => (y,z)) (continuousOn_id.prodMk continuousOn_const) (fun _ h => ⟨h,trivial⟩)
    have H := intervalIntegral.integral_add_adjacent_intervals ((hc.mono (uIcc_subset_Icc (hr z) hv)).intervalIntegrable (μ := volume)) ((hc.mono (uIcc_subset_Icc hv hu)).intervalIntegrable)
    change (∫ y in e z..u, A y z) - (∫ y in e z..v, A y z) = _
    unfold Diplom.FF; linarith
  rw [eqf] at hh; exact hh.deriv.symm
theorem native_at {Q A : ℝ → ℝ → ℝ} {e p : ℝ → ℝ} {l r X s : ℝ} (law : SegmentLaw Q A e p l r X)
    (hl : l < r) (hA : ContDiffOn ℝ 3 (Function.uncurry A) (Icc l r ×ˢ univ)) (he : ContDiff ℝ 3 e) (her : ∀ t, e t ∈ Icc l r)
    (hX : X ≠ 0) (hs : s ∈ Ioo (0:ℝ) 1) (t : ℝ) (hu : e t + Q (X*s) t ∈ Icc l r) :
    let u := e t + Q (X*s) t
    HasDerivAt (fun ξ => deriv (Q ξ) t) (A u t * deriv (Q (X*s)) t + (A u t - A (e t) t)*deriv e t + deriv (fun z => Diplom.FF (fun v => A v z) (e t) u) t) (X*s) := by
  let u := e t + Q (X*s) t
  have h := ((law t).2 s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hU := directions hl hA he her X s u t (Ioo_subset_Icc_self hs) hu
  have hE := directions hl hA he her X s (e t) t (Ioo_subset_Icc_self hs) (her t)
  let B := fieldDirection (field A e X) l r (0,1,0)
  let D := fieldDirection (field A e X) l r (0,0,1)
  let S := A u t * deriv (Q (X*s)) t + (A u t-A (e t) t)*deriv e t + deriv (fun z => Diplom.FF (fun v => A v z) (e t) u) t
  have eqc : B s u t * deriv (Q (X*s)) t + (B s u t - B s (e t) t)*deriv e t + (D s u t-D s (e t) t) = X*S := by
    dsimp only [B,D,S]
    rw [hU.1,hU.2,hE.1,hE.2,← fixed_difference hl hA he her hu (her t) t]; ring
  change HasDerivAt (fun z => deriv (Q (X*z)) t) (B s u t * deriv (Q (X*s)) t + (B s u t - B s (e t) t)*deriv e t + (D s u t-D s (e t) t)) s at h
  rw [eqc] at h
  have hx : (X*s)/X = s := mul_div_cancel_left₀ s hX
  have hp : HasDerivAt (fun z : ℝ => z/X) (1/X) (X*s) := (hasDerivAt_id _).div_const X
  have hh := (h.comp_of_eq (X*s) hp hx.symm)
  have eqf (z : ℝ) : X*(z/X) = z := by field_simp
  change HasDerivAt (fun z => deriv (Q (X*(z/X))) t) ((X*S)*(1/X)) (X*s) at hh
  simpa only [eqf,one_div, mul_right_comm X S, mul_inv_cancel₀ hX,one_mul] using hh
theorem law_at_nonzero {Q A : ℝ → ℝ → ℝ} {e p : ℝ → ℝ} {l r ξ : ℝ} (hξ : ξ ≠ 0) (law : SegmentLaw Q A e p l r (2*ξ))
    (hl : l < r) (hA : ContDiffOn ℝ 3 (Function.uncurry A) (Icc l r ×ˢ univ)) (he : ContDiff ℝ 3 e) (her : ∀ t, e t ∈ Icc l r)
    (t : ℝ) (hu : e t + Q ξ t ∈ Icc l r) :
    let u := e t + Q ξ t
    HasDerivAt (fun z => deriv (Q z) t) (A u t * deriv (Q ξ) t + (A u t-A (e t) t)*deriv e t + deriv (fun z => Diplom.FF (fun v => A v z) (e t) u) t) ξ := by
  have hs : (1/2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num,by norm_num⟩
  have hmid : (2*ξ)*(1/2) = ξ := by ring
  simpa only [hmid] using native_at law hl hA he her (mul_ne_zero (by norm_num) hξ) hs t (hmid.symm ▸ hu)
end DiplomPhysical.Pullback.NativeLayerLaw
namespace DiplomPhysical.Pullback.LayerForcing
open Set Filter MeasureTheory MatchingIntegral NativeLayerLaw
open scoped Topology intervalIntegral ContDiff
theorem period_deriv {f : ℝ → ℝ} {T : ℝ} (hp : Function.Periodic f T) : Function.Periodic (deriv f) T := by
  intro t
  have eqf : (fun z => f (z+T)) = f := funext hp
  rw [← deriv_comp_add_const f T t,eqf]
theorem uniform_state_lip {g : ℝ → ℝ → ℝ} {l r T : ℝ} (hT : 0 < T)
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) (Icc l r ×ˢ univ)) (hp : ∀ y ∈ Icc l r, Function.Periodic (g y) T) :
    ∃ K ≥ 0, ∀ t u v, u ∈ Icc l r → v ∈ Icc l r → |g u t-g v t| ≤ K*|u-v| := by
  let S := Icc l r ×ˢ Icc 0 T
  have hc : ContDiffOn ℝ 1 (Function.uncurry g) S := hg.mono (fun _ h => ⟨h.1,trivial⟩)
  obtain ⟨K,hK⟩ := hc.exists_lipschitzOnWith one_ne_zero ((convex_Icc l r).prod (convex_Icc 0 T)) (isCompact_Icc.prod isCompact_Icc)
  refine ⟨K,K.coe_nonneg,?_⟩
  intro t u v hu hv
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico hT t 0
  have ht : t-k•T ∈ Icc (0:ℝ) T := ⟨hk.1,by simpa using hk.2.le⟩
  have H := hK.dist_le_mul (u,t-k•T) ⟨hu,ht⟩ (v,t-k•T) ⟨hv,ht⟩
  simpa only [Function.uncurry_apply_pair,(hp u hu).sub_zsmul_eq,(hp v hv).sub_zsmul_eq,Prod.dist_eq,dist_self,Real.dist_eq,max_eq_left (abs_nonneg (u-v))] using H
theorem forcing_bound {A : ℝ → ℝ → ℝ} {e : ℝ → ℝ} {l r T : ℝ} (hl : l < r) (hT : 0 < T)
    (hA : ContDiffOn ℝ 3 (Function.uncurry A) (Icc l r ×ˢ univ)) (hper : ∀ y ∈ Icc l r, Function.Periodic (A y) T)
    (he : ContDiff ℝ 1 e) (eper : Function.Periodic e T) (her : ∀ t, e t ∈ Icc l r) :
    ∃ K ≥ 0, ∀ t u, u ∈ Icc l r →
      |(A u t-A (e t) t)*deriv e t + deriv (fun z => Diplom.FF (fun v => A v z) (e t) u) t| ≤ K*|u-e t| := by
  let J := fun y t => Diplom.FF (fun v => A v t) l y
  have hJ : ContDiffOn ℝ 3 (Function.uncurry J) (Icc l r ×ˢ univ) := state_primitive 3 hl hA
  have hD : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => deriv (J q.1) q.2) (Icc l r ×ˢ univ) := by
    let S := Icc l r ×ˢ (univ : Set ℝ)
    have hu : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hl).prod uniqueDiffOn_univ
    have hdir : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => fderivWithin ℝ (Function.uncurry J) S q (0,1)) S := fun q hq =>
      (hJ q hq).fderivWithin_right_apply (k := fun _ => (0,1)) contDiffWithinAt_const hu (by norm_num) hq
    apply hdir.congr
    intro q hq
    have H := (hJ.differentiableOn (by norm_num) q hq).hasFDerivWithinAt
    have ht : HasDerivAt (fun z : ℝ => (q.1,z)) (0,1) q.2 := (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
    exact (H.comp_hasDerivAt_of_eq (l := Function.uncurry J) q.2 ht (Eventually.of_forall (fun z => (show (q.1,z) ∈ S from ⟨hq.1,trivial⟩))) rfl).deriv
  have jp (y : ℝ) (hy : y ∈ Icc l r) : Function.Periodic (J y) T := fun t => intervalIntegral.integral_congr
    (fun v hv => hper v (uIcc_subset_Icc (show l ∈ Icc l r from ⟨le_rfl,hl.le⟩) hy hv) t)
  obtain ⟨L,hL,lipA⟩ := uniform_state_lip hT (hA.of_le (by norm_num)) hper
  obtain ⟨M,hM,lipJ⟩ := uniform_state_lip (g := fun y => deriv (J y)) hT hD (fun y hy => period_deriv (jp y hy))
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn he.continuous_deriv_one.continuousOn
  have hCpos := (norm_nonneg (deriv e 0)).trans (hC 0 ⟨le_rfl,hT.le⟩)
  refine ⟨L*C+M,add_nonneg (mul_nonneg hL hCpos) hM,?_⟩
  intro t u hu
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico hT t 0
  have ht : t-k•T ∈ Icc (0:ℝ) T := ⟨hk.1,by simpa using hk.2.le⟩
  have hde : |deriv e t| ≤ C := by simpa only [Real.norm_eq_abs,(period_deriv eper).sub_zsmul_eq] using hC _ ht
  have hid := fixed_difference (e := fun _ => l) hl hA contDiff_const (fun _ => ⟨le_rfl,hl.le⟩) hu (her t) t
  have hG := lipJ t u (e t) hu (her t)
  change |deriv (J u) t - deriv (J (e t)) t| ≤ _ at hG
  rw [← hid]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have hm := mul_le_mul (lipA t u (e t) hu (her t)) hde (abs_nonneg _) (mul_nonneg hL (abs_nonneg _))
  linarith [add_le_add hm hG, mul_right_comm L |u-e t| C, add_mul (L*C) M |u-e t|]
open FirstJet ThirdCoefficients JointCThree PhysicalRoot
noncomputable def forcing (A : ℝ → ℝ → ℝ) (e : ℝ → ℝ) (t u : ℝ) :=
  (A u t - A (e t) t)*deriv e t + deriv (fun z => Diplom.FF (fun v => A v z) (e t) u) t
theorem physical_forcing_bound {P : EquationData} {φm φp : ℝ → ℝ → ℝ} (h : ReducedOnSides P φm φp)
    (hx : ContDiff ℝ 3 P.x0) (hAm : SliceC3 P.Am P.stateLo P.stateHi (leftClosed P.x0))
    (hfm : SliceC3 P.fm P.stateLo P.stateHi (leftClosed P.x0)) (hum : ContDiff ℝ 3 P.um)
    (hAp : SliceC3 P.Ap P.stateLo P.stateHi (rightClosed P.x0))
    (hfp : SliceC3 P.fp P.stateLo P.stateHi (rightClosed P.x0)) (hup : ContDiff ℝ 3 P.up)
    (mp : InterfacePeriodic P P.Am) (pp : InterfacePeriodic P P.Ap) :
    let a := fun t => φm (P.x0 t) t
    let b := fun t => φp (P.x0 t) t
    ∃ K ≥ 0, ∀ t u, u ∈ Icc P.stateLo P.stateHi →
      |forcing (fun y z => P.Am y (P.x0 z) z 0) a t u| ≤ K*|u-a t| ∧
      |forcing (fun y z => P.Ap y (P.x0 z) z 0) b t u| ≤ K*|u-b t| := by
  let a := fun t => φm (P.x0 t) t
  let b := fun t => φp (P.x0 t) t
  have ml t : (P.x0 t,t) ∈ leftClosed P.x0 := ⟨(h.geometry.interface_inside t).1.le,le_rfl⟩
  have mr t : (P.x0 t,t) ∈ rightClosed P.x0 := ⟨le_rfl,(h.geometry.interface_inside t).2.le⟩
  have ap : Function.Periodic a P.T := fun t => by simpa only [a,h.geometry.interface_periodic] using h.periodic_m _ (ml t)
  have bp : Function.Periodic b P.T := fun t => by simpa only [b,h.geometry.interface_periodic] using h.periodic_p _ (mr t)
  let g := fun q : ℝ × ℝ => (q.1,P.x0 q.2,q.2)
  have hg : ContDiff ℝ 3 g := contDiff_fst.prodMk ((hx.comp contDiff_snd).prodMk contDiff_snd)
  obtain ⟨k,hk,hm⟩ := forcing_bound (A := fun y t => P.Am y (P.x0 t) t 0) (state_interval_nondegenerate h) h.geometry.period_pos
    (hAm.comp hg.contDiffOn (fun q hq => ⟨hq.1,ml q.2⟩)) (fun y hy t => by simpa only [h.geometry.interface_periodic] using mp y hy t)
    ((left_trace_c3 h hx hAm hfm hum).of_le (by norm_num)) ap (fun t => h.range_m _ (ml t))
  obtain ⟨k',hk',hr⟩ := forcing_bound (A := fun y t => P.Ap y (P.x0 t) t 0) (state_interval_nondegenerate h) h.geometry.period_pos
    (hAp.comp hg.contDiffOn (fun q hq => ⟨hq.1,mr q.2⟩)) (fun y hy t => by simpa only [h.geometry.interface_periodic] using pp y hy t)
    ((right_trace_c3 h hx hAp hfp hup).of_le (by norm_num)) bp (fun t => h.range_p _ (mr t))
  refine ⟨max k k',hk.trans (le_max_left _ _),fun t u hu => ?_⟩
  exact ⟨(hm t u hu).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)),
    (hr t u hu).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))⟩
end DiplomPhysical.Pullback.LayerForcing
namespace DiplomPhysical.Pullback.LayerTailSign
open Set Filter FirstJet ThirdCoefficients JointCThree PhysicalRoot HalfDecay LayerForcing DiplomEngine.FirstOrderGeneral.Phase
open scoped Topology ContDiff
theorem positive_periodic_tube {A : ℝ → ℝ → ℝ} {e : ℝ → ℝ} {l r T : ℝ} (hT : 0 < T)
    (hA : ContDiffOn ℝ 1 (Function.uncurry A) (Icc l r ×ˢ univ)) (hp : ∀ y ∈ Icc l r, Function.Periodic (A y) T)
    (he : Continuous e) (ep : Function.Periodic e T) (er : ∀ t, e t ∈ Icc l r) (hsign : ∀ t, 0 < A (e t) t) :
    ∃ δ > 0, ∃ μ > 0, ∀ t u, u ∈ Icc l r → |u-e t| ≤ δ → μ ≤ A u t := by
  let f := fun t => A (e t) t
  have hf : Continuous f := hA.continuousOn.comp_continuous (he.prodMk continuous_id) (fun t => ⟨er t,trivial⟩)
  have pf : Function.Periodic f T := fun t => by simpa only [f,ep t] using hp _ (er t) t
  obtain ⟨z,hz,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT.le) (hf.continuousOn : ContinuousOn f (Icc 0 T))
  have hm (t : ℝ) : f z ≤ f t := by
    obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico hT t 0
    rw [← pf.sub_zsmul_eq (x := t) k]; exact hmin ⟨hk.1,by simpa using hk.2.le⟩
  obtain ⟨L,hL,lip⟩ := uniform_state_lip hT hA hp
  have hzpos : 0 < f z := hsign z
  have hden : 0 < L+1 := by linarith
  refine ⟨(f z/2)/(L+1),div_pos (half_pos hzpos) hden,f z/2,half_pos hzpos,?_⟩
  intro t u hu hδ
  have hb := (le_div_iff₀ hden).mp hδ
  have hh := (abs_le.mp (lip t u (e t) hu (er t))).1
  change f z/2 ≤ A u t
  have ht : f z ≤ A (e t) t := hm t
  nlinarith [abs_nonneg (u-e t)]
theorem tail_radius {C k δ : ℝ} (hk : 0 < k) (hd : 0 < δ) :
    ∃ R > 0, ∀ x ≥ R, C*Real.exp (-k*x) ≤ δ := by
  have hx : Tendsto (fun x : ℝ => -k*x) atTop atBot := (tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hk)).mpr tendsto_id
  have hh : Tendsto (fun x : ℝ => C*Real.exp (-k*x)) atTop (𝓝 0) := by simpa using (Real.tendsto_exp_atBot.comp hx).const_mul C
  obtain ⟨a,ha⟩ := eventually_atTop.mp (hh.eventually (eventually_lt_nhds hd))
  exact ⟨max 1 a,lt_of_lt_of_le one_pos (le_max_left _ _),fun x h => (ha x ((le_max_right _ _).trans h)).le⟩
theorem physical_tail_sign {P : EquationData} {φm φp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} (h : ReducedOnSides P φm φp)
    (hx : ContDiff ℝ 3 P.x0) (hAm : SliceC3 P.Am P.stateLo P.stateHi (leftClosed P.x0))
    (hfm : SliceC3 P.fm P.stateLo P.stateHi (leftClosed P.x0)) (hum : ContDiff ℝ 3 P.um)
    (hAp : SliceC3 P.Ap P.stateLo P.stateHi (rightClosed P.x0))
    (hfp : SliceC3 P.fp P.stateLo P.stateHi (rightClosed P.x0)) (hup : ContDiff ℝ 3 P.up)
    (mp : InterfacePeriodic P P.Am) (pp : InterfacePeriodic P P.Ap)
    (tr : Diplom.Transversality P.Am P.Ap P.x0 φm φp P.T p₀) (phase : Diplom.PhaseCondition P.Am P.Ap P.x0 φm φp) :
    ∃ R > 0, ∃ μ > 0, ∀ t (Qm Qp : ℝ → ℝ),
      LeftProfile (fun y => P.Am y (P.x0 t) t 0) (φm (P.x0 t) t) (p₀ t) Qm →
      RightProfile (fun y => P.Ap y (P.x0 t) t 0) (φp (P.x0 t) t) (p₀ t) Qp →
      (∀ ξ ≤ -R, μ ≤ P.Am (φm (P.x0 t) t + Qm ξ) (P.x0 t) t 0) ∧
      (∀ ξ ≥ R, P.Ap (φp (P.x0 t) t + Qp ξ) (P.x0 t) t 0 ≤ -μ) := by
  let a := fun t => φm (P.x0 t) t
  let b := fun t => φp (P.x0 t) t
  have ml t : (P.x0 t,t) ∈ leftClosed P.x0 := ⟨(h.geometry.interface_inside t).1.le,le_rfl⟩
  have mr t : (P.x0 t,t) ∈ rightClosed P.x0 := ⟨le_rfl,(h.geometry.interface_inside t).2.le⟩
  have ap : Function.Periodic a P.T := fun t => by simpa only [a,h.geometry.interface_periodic] using h.periodic_m _ (ml t)
  have bp : Function.Periodic b P.T := fun t => by simpa only [b,h.geometry.interface_periodic] using h.periodic_p _ (mr t)
  let g := fun q : ℝ × ℝ => (q.1,P.x0 q.2,q.2)
  have hg : ContDiff ℝ 3 g := contDiff_fst.prodMk ((hx.comp contDiff_snd).prodMk contDiff_snd)
  have h1 : (1:ℕ∞ω) ≤ 3 := by norm_num
  obtain ⟨d₁,hd₁,m₁,hm₁,H₁⟩ := positive_periodic_tube (A := fun y t => P.Am y (P.x0 t) t 0) h.geometry.period_pos
    ((hAm.comp hg.contDiffOn (fun q hq => ⟨hq.1,ml q.2⟩)).of_le h1) (fun y hy t => by simpa only [h.geometry.interface_periodic] using mp y hy t)
    (left_trace_c3 h hx hAm hfm hum).continuous ap (fun t => h.range_m _ (ml t)) (fun t => h.sign_m _ (ml t))
  obtain ⟨d₂,hd₂,m₂,hm₂,H₂⟩ := positive_periodic_tube (A := fun y t => -P.Ap y (P.x0 t) t 0) h.geometry.period_pos
    (((hAp.comp hg.contDiffOn (fun q hq => ⟨hq.1,mr q.2⟩)).of_le h1).neg) (fun y hy t => by simp only [h.geometry.interface_periodic,pp y hy t])
    (right_trace_c3 h hx hAp hfp hup).continuous bp (fun t => h.range_p _ (mr t)) (fun t => neg_pos.mpr (h.sign_p _ (mr t)))
  obtain ⟨k,hk,H⟩ := physical_profile_decay h hx hAm hfm hum hAp hfp hup mp pp tr phase
  obtain ⟨R,hR,small⟩ := tail_radius (C := P.stateHi-P.stateLo) hk (lt_min hd₁ hd₂)
  refine ⟨R,hR,min m₁ m₂,lt_min hm₁ hm₂,?_⟩
  intro t Qm Qp L Rprof
  obtain ⟨Lm,Rp⟩ := H t Qm Qp L Rprof
  have ha := h.range_m _ (ml t); have hb := h.range_p _ (mr t); have hi := tr.in_interval t
  constructor
  · intro ξ hξ
    have hz : ξ ≤ 0 := by linarith
    have hsmall := small (-ξ) (by linarith)
    rw [neg_mul_neg] at hsmall
    obtain ⟨hpos,hamp⟩ := L.amplitude ξ hz
    apply (min_le_left m₁ m₂).trans (H₁ t _ ⟨by linarith [ha.1],by linarith [hb.2,hi.2]⟩ ?_)
    simpa only [a,add_sub_cancel_left] using (Lm ξ hz).trans (hsmall.trans (min_le_left _ _))
  · intro ξ hξ
    have hz : 0 ≤ ξ := hR.le.trans hξ
    obtain ⟨hamp,hneg⟩ := Rprof.amplitude ξ hz
    have hnear : |b t+Qp ξ-b t| ≤ d₂ := by simpa only [add_sub_cancel_left] using (Rp ξ hz).trans ((small ξ hξ).trans (min_le_right _ _))
    have hh := H₂ t (b t+Qp ξ) ⟨by dsimp [b]; linarith [ha.1,hi.1],by dsimp [b]; linarith [hb.2]⟩ hnear
    change m₂ ≤ -P.Ap (φp (P.x0 t) t+Qp ξ) (P.x0 t) t 0 at hh
    linarith [min_le_right m₁ m₂]
end DiplomPhysical.Pullback.LayerTailSign
namespace DiplomPhysical.Pullback.LayerTimeCore
open Set ParameterDerivativeContract JointVariation VariationTwo LayerForcing FiniteLayerTime FirstJet ThirdCoefficients PhysicalRoot DiplomEngine.FirstOrderGeneral.Phase
open scoped ContDiff Topology
theorem scaled_core_bound {Q : ℝ → ℝ → ℝ} {X T : ℝ} (hT : 0 < T) (hp : ∀ ξ, Function.Periodic (Q ξ) T)
    (hc : ContDiffOn ℝ 1 (fun z : ℝ × ℝ => Q (X*z.1) z.2) strip) :
    ∃ C ≥ 0, ∀ t s, s ∈ spatialInterval → |deriv (Q (X*s)) t| ≤ C := by
  let K := spatialInterval ×ˢ Icc (0:ℝ) T
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hdt : ContinuousOn (fun z : ℝ × ℝ => deriv (Q (X*z.1)) z.2) strip :=
    contDiffOn_zero.mp (slice_dt_regular 0 (f := fun s t => Q (X*s) t) hc)
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (hdt.mono (fun _ h => ⟨h.1,trivial⟩))
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  intro t s hs
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico hT t 0
  have ht : t-k•T ∈ Icc (0:ℝ) T := ⟨hk.1,by simpa using hk.2.le⟩
  have Hb := hC (s,t-k•T) ⟨hs,ht⟩
  simpa only [Real.norm_eq_abs,(period_deriv (hp (X*s))).sub_zsmul_eq] using Hb.trans (le_max_right 0 C)
theorem physical_core_bound {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} (h : ReducedOnSides P φm φp)
    (hx : ContDiff ℝ 3 P.x0) (hAm : SliceC3 P.Am P.stateLo P.stateHi (leftClosed P.x0))
    (hfm : SliceC3 P.fm P.stateLo P.stateHi (leftClosed P.x0)) (hum : ContDiff ℝ 3 P.um)
    (hAp : SliceC3 P.Ap P.stateLo P.stateHi (rightClosed P.x0))
    (hfp : SliceC3 P.fp P.stateLo P.stateHi (rightClosed P.x0)) (hup : ContDiff ℝ 3 P.up)
    (mp : InterfacePeriodic P P.Am) (pp : InterfacePeriodic P P.Ap)
    (tr : Diplom.Transversality P.Am P.Ap P.x0 φm φp P.T p₀)
    (L : ∀ t, LeftProfile (fun y => P.Am y (P.x0 t) t 0) (φm (P.x0 t) t) (p₀ t) (fun ξ => Qm ξ t))
    (H : ∀ t, RightProfile (fun y => P.Ap y (P.x0 t) t 0) (φp (P.x0 t) t) (p₀ t) (fun ξ => Qp ξ t))
    (mpQ : ∀ ξ, Function.Periodic (Qm ξ) P.T) (ppQ : ∀ ξ, Function.Periodic (Qp ξ) P.T) (R : ℝ) (hR : 0 < R) :
    ∃ C ≥ 0, ∀ t ξ, (ξ ∈ Icc (-R) 0 → |deriv (Qm ξ) t| ≤ C) ∧ (ξ ∈ Icc 0 R → |deriv (Qp ξ) t| ≤ C) := by
  obtain ⟨hm,hp⟩ := physical_segments_c1 h hx hAm hfm hum hAp hfp hup mp pp tr L H
  obtain ⟨C,hC,bm⟩ := scaled_core_bound h.geometry.period_pos mpQ (hm (-R) (neg_nonpos.mpr hR.le))
  obtain ⟨D,_,bp⟩ := scaled_core_bound h.geometry.period_pos ppQ (hp R hR.le)
  refine ⟨max C D,hC.trans (le_max_left _ _),?_⟩
  intro t ξ; constructor
  · intro hξ
    have hs : ξ/(-R) ∈ spatialInterval := ⟨div_nonneg_of_nonpos hξ.2 (neg_nonpos.mpr hR.le),(div_le_one_of_neg (neg_neg_of_pos hR)).mpr hξ.1⟩
    have hb := bm t _ hs
    have heq : -R * (ξ/(-R)) = ξ := by field_simp
    rw [heq] at hb; exact hb.trans (le_max_left _ _)
  · intro hξ
    have hs : ξ/R ∈ spatialInterval := ⟨div_nonneg hξ.1 hR.le,(div_le_one hR).mpr hξ.2⟩
    have hb := bp t _ hs
    have heq : R * (ξ/R) = ξ := by field_simp
    rw [heq] at hb; exact hb.trans (le_max_right _ _)
end DiplomPhysical.Pullback.LayerTimeCore
namespace DiplomPhysical.Pullback.TailComparison
open Set
theorem no_excursion {f : ℝ → ℝ} {y : ℝ} (hy : 0 ≤ y) (hc : ContinuousOn f (Icc 0 y))
    (hd : DifferentiableOn ℝ f (Ioo 0 y)) (h0 : f 0 ≤ 0)
    (hn : ∀ x ∈ Ioo 0 y, 0 < f x → deriv f x ≤ 0) : f y ≤ 0 := by
  by_contra! hpos
  let Z := Icc (0:ℝ) y ∩ f ⁻¹' {0}
  obtain ⟨v,hv,hv0⟩ := intermediate_value_Icc hy hc (show (0:ℝ) ∈ Icc (f 0) (f y) from ⟨h0,hpos.le⟩)
  have hZ : IsCompact Z := isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨r,hr,hmax⟩ := hZ.exists_isMaxOn (show Z.Nonempty from ⟨v,hv,hv0⟩) continuous_id.continuousOn
  have hr0 : f r = 0 := hr.2
  have hry : r < y := lt_of_le_of_ne hr.1.2 (fun h => by rw [h] at hr0; linarith)
  obtain ⟨x,hx,hslope⟩ := exists_deriv_eq_slope f hry (hc.mono (Icc_subset_Icc hr.1.1 le_rfl)) (hd.mono (Ioo_subset_Ioo hr.1.1 le_rfl))
  have hxpos : 0 < f x := by
    by_contra! hnpos
    obtain ⟨v,hv,hv0⟩ := intermediate_value_Icc hx.2.le (hc.mono (Icc_subset_Icc (hr.1.1.trans hx.1.le) le_rfl)) (show (0:ℝ) ∈ Icc (f x) (f y) from ⟨hnpos,hpos.le⟩)
    have hvZ : v ∈ Z := ⟨⟨hr.1.1.trans (hx.1.le.trans hv.1),hv.2⟩,hv0⟩
    exact (not_lt_of_ge (show v ≤ r from hmax hvZ)) (hx.1.trans_le hv.1)
  have H := hn x ⟨hr.1.1.trans_lt hx.1,hx.2⟩ hxpos
  rw [hslope,hr0,sub_zero] at H
  exact (not_lt_of_ge H) (div_pos hpos (sub_pos.mpr hry))
theorem outward_upper {u b g : ℝ → ℝ} {μ κ h lam D : ℝ}
    (hc : ContinuousOn u (Ici 0)) (hd : ∀ x > 0, HasDerivAt u (b x*u x+g x) x)
    (hb : ∀ x > 0, b x ≤ -μ) (hg : ∀ x > 0, g x ≤ h*Real.exp (-κ*x))
    (h0 : u 0 ≤ D) (hD : 0 < D) (hh : 0 ≤ h) (hl : 0 < lam) (hlm : lam < μ) (hlk : lam < κ)
    (hdom : h ≤ (μ-lam)*D) (y : ℝ) (hy : 0 ≤ y) : u y ≤ D*Real.exp (-lam*y) := by
  let B := fun x : ℝ => D*Real.exp (-lam*x)
  have bd (x : ℝ) : HasDerivAt B (-(lam*B x)) x := by
    convert! ((((hasDerivAt_id x).const_mul (-lam)).exp).const_mul D) using 1
    simp [B]; ring
  let w := fun x => u x - B x
  have wd (x : ℝ) (hx : 0 < x) : HasDerivAt w (b x*u x+g x+lam*B x) x := by
    simpa [w,Pi.sub_def] using (hd x hx).sub (bd x)
  have H := no_excursion (f := w) hy ((hc.mono (fun _ hx => hx.1)).sub (fun x _ => (bd x).continuousAt.continuousWithinAt))
    (fun x hx => (wd x hx.1).differentiableAt.differentiableWithinAt) (by simpa [w,B] using sub_nonpos.mpr h0) (by
      intro x hx hw
      change 0 < u x-B x at hw
      have hB : 0 < B x := mul_pos hD (Real.exp_pos _)
      have hbx := mul_le_mul_of_nonneg_right (hb x hx.1) (by linarith : 0 ≤ u x)
      have hexp : Real.exp (-κ*x) ≤ Real.exp (-lam*x) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hlk.le) hx.1.le)
      have hforce := (hg x hx.1).trans ((mul_le_mul_of_nonneg_left hexp hh).trans (mul_le_mul_of_nonneg_right hdom (Real.exp_pos _).le))
      rw [(wd x hx.1).deriv]; dsimp only [B] at *
      nlinarith [mul_pos (hl.trans hlm) (sub_pos.mpr (sub_pos.mp hw))])
  exact sub_nonpos.mp H
theorem outward_abs {u b g : ℝ → ℝ} {μ κ h lam D : ℝ}
    (hc : ContinuousOn u (Ici 0)) (hd : ∀ x > 0, HasDerivAt u (b x*u x+g x) x)
    (hb : ∀ x > 0, b x ≤ -μ) (hg : ∀ x > 0, |g x| ≤ h*Real.exp (-κ*x))
    (h0 : |u 0| ≤ D) (hD : 0 < D) (hh : 0 ≤ h) (hl : 0 < lam) (hlm : lam < μ) (hlk : lam < κ)
    (hdom : h ≤ (μ-lam)*D) (y : ℝ) (hy : 0 ≤ y) : |u y| ≤ D*Real.exp (-lam*y) := by
  have up := outward_upper hc hd hb (fun x hx => (le_abs_self _).trans (hg x hx)) ((le_abs_self _).trans h0) hD hh hl hlm hlk hdom y hy
  have dn := outward_upper (u := fun x => -u x) (b := b) (g := fun x => -g x) hc.neg (fun x hx => by
    simpa [Pi.neg_def,mul_neg,add_comm] using (hd x hx).neg) hb (fun x hx => (neg_le_abs _).trans (hg x hx)) ((neg_le_abs _).trans h0) hD hh hl hlm hlk hdom y hy
  exact abs_le.mpr ⟨by linarith,up⟩
end DiplomPhysical.Pullback.TailComparison
namespace DiplomPhysical.Pullback.TailComparison
open Set
theorem two_tails {Vm Vp am ap Sm Sp : ℝ → ℝ → ℝ} {R μ κ H C₀ : ℝ}
    (hR : 0 < R) (hm : 0 < μ) (hk : 0 < κ) (hH : 0 ≤ H) (hC : 0 ≤ C₀)
    (dm : ∀ t x, x < 0 → HasDerivAt (fun z => Vm z t) (am x t * Vm x t + Sm x t) x)
    (dp : ∀ t x, 0 < x → HasDerivAt (fun z => Vp z t) (ap x t * Vp x t + Sp x t) x)
    (signm : ∀ t x, x ≤ -R → μ ≤ am x t) (signp : ∀ t x, R ≤ x → ap x t ≤ -μ)
    (fm : ∀ t x, x ≤ -R → |Sm x t| ≤ H*Real.exp (-κ*|x|))
    (fp : ∀ t x, R ≤ x → |Sp x t| ≤ H*Real.exp (-κ*|x|))
    (core : ∀ t x, (x ∈ Icc (-R) 0 → |Vm x t| ≤ C₀) ∧ (x ∈ Icc 0 R → |Vp x t| ≤ C₀)) :
    ∃ C > 0, ∃ lam > 0, lam < min μ κ ∧ ∀ t x,
      (x ≤ 0 → |Vm x t| ≤ C*Real.exp (-lam*|x|)) ∧ (0 ≤ x → |Vp x t| ≤ C*Real.exp (-lam*|x|)) := by
  let lam := min μ κ / 2
  have hl : 0 < lam := half_pos (lt_min hm hk)
  have hlt : lam < min μ κ := half_lt_self (lt_min hm hk)
  have hlm := hlt.trans_le (min_le_left _ _); have hlk := hlt.trans_le (min_le_right _ _)
  let h := H * Real.exp (-κ*R)
  have hh : 0 ≤ h := mul_nonneg hH (Real.exp_pos _).le
  let D := 1+C₀+h/(μ-lam)
  have hgap : 0 < μ-lam := sub_pos.mpr hlm
  have hDC : C₀ ≤ D := by dsimp [D]; linarith [div_nonneg hh hgap.le]
  have hD : 0 < D := by dsimp [D]; linarith [div_nonneg hh hgap.le]
  have hdom : h ≤ (μ-lam)*D := by dsimp [D]; field_simp; nlinarith [mul_nonneg hgap.le hC]
  refine ⟨Real.exp (lam*R)*D,mul_pos (Real.exp_pos _) hD,lam,hl,hlt,?_⟩
  intro t x
  have dexp (j z : ℝ) : Real.exp (-j*(R+z)) = Real.exp (-j*R)*Real.exp (-j*z) := by rw [mul_add,Real.exp_add]
  have shift (z : ℝ) : D*Real.exp (-lam*(z-R)) = Real.exp (lam*R)*D*Real.exp (-lam*z) := by
    rw [show -lam*(z-R)=lam*R+(-lam*z) by ring,Real.exp_add]; ring
  have central (hx : |x| ≤ R) : C₀ ≤ Real.exp (lam*R)*D*Real.exp (-lam*|x|) := by
    rw [← shift]; exact hDC.trans (le_mul_of_one_le_right hD.le (Real.one_le_exp (by nlinarith [mul_nonneg hl.le (sub_nonneg.mpr hx)])))
  constructor
  · intro hx; by_cases hy : -R ≤ x
    · exact ((core t x).1 ⟨hy,hx⟩).trans (central (by rw [abs_of_nonpos hx]; linarith))
    · let u := fun z => Vm (-R-z) t
      have du (z : ℝ) (hz : 0 ≤ z) : HasDerivAt u ((-am (-R-z) t)*u z + -Sm (-R-z) t) z := by
        have hd := (dm t (-R-z) (by linarith)).comp z ((hasDerivAt_id z).const_sub (-R))
        simpa [u,Function.comp_def,add_comm] using hd
      have y0 : 0 ≤ -x-R := by linarith
      have heq : -R-(-x-R)=x := by ring
      have hb := outward_abs (u := u) (b := fun z => -am (-R-z) t) (g := fun z => -Sm (-R-z) t)
        (fun z hz => (du z hz).continuousAt.continuousWithinAt) (fun z hz => du z hz.le)
        (fun z hz => neg_le_neg (signm t _ (by linarith))) (fun z hz => by
          have Hf := fm t (-R-z) (by linarith); rw [abs_of_nonpos (by linarith : -R-z ≤ 0),show -(-R-z)=R+z by ring,dexp] at Hf
          simpa only [abs_neg,h,mul_assoc] using Hf)
        (by simpa [u] using ((core t (-R)).1 ⟨le_rfl, neg_nonpos.mpr hR.le⟩).trans hDC) hD hh hl hlm hlk hdom (-x-R) y0
      rw [abs_of_nonpos hx,← shift]; simpa only [u,heq] using hb
  · intro hx; by_cases hy : x ≤ R
    · exact ((core t x).2 ⟨hx,hy⟩).trans (central (by rwa [abs_of_nonneg hx]))
    · let u := fun z => Vp (R+z) t
      have du (z : ℝ) (hz : 0 ≤ z) : HasDerivAt u (ap (R+z) t*u z + Sp (R+z) t) z := by
        simpa [u,Function.comp_def] using (dp t (R+z) (by linarith)).comp z ((hasDerivAt_id z).const_add R)
      have heq : R+(x-R)=x := by ring
      have hb := outward_abs (u := u) (b := fun z => ap (R+z) t) (g := fun z => Sp (R+z) t)
        (fun z hz => (du z hz).continuousAt.continuousWithinAt) (fun z hz => du z hz.le)
        (fun z hz => signp t _ (by linarith)) (fun z hz => by
          have Hf := fp t (R+z) (by linarith); rw [abs_of_nonneg (by linarith : 0 ≤ R+z),dexp] at Hf
          simpa only [h,mul_assoc] using Hf)
        (by simpa [u] using ((core t R).2 ⟨hR.le,le_rfl⟩).trans hDC) hD hh hl hlm hlk hdom (x-R) (by linarith)
      rw [abs_of_nonneg hx,← shift]; simpa only [u,heq] using hb
end DiplomPhysical.Pullback.TailComparison
namespace DiplomPhysical.Pullback.TailComparison
open Set FirstJet ThirdCoefficients PhysicalRoot LayerTimeCore LayerTailSign HalfDecay LayerForcing JointCThree LayerTimeLaw NativeLayerLaw DiplomEngine.FirstOrderGeneral.Phase
theorem physical_dt_decay {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} (h : ReducedOnSides P φm φp)
    (hx : ContDiff ℝ 3 P.x0) (hAm : SliceC3 P.Am P.stateLo P.stateHi (leftClosed P.x0))
    (hfm : SliceC3 P.fm P.stateLo P.stateHi (leftClosed P.x0)) (hum : ContDiff ℝ 3 P.um)
    (hAp : SliceC3 P.Ap P.stateLo P.stateHi (rightClosed P.x0))
    (hfp : SliceC3 P.fp P.stateLo P.stateHi (rightClosed P.x0)) (hup : ContDiff ℝ 3 P.up)
    (mp : InterfacePeriodic P P.Am) (pp : InterfacePeriodic P P.Ap)
    (tr : Diplom.Transversality P.Am P.Ap P.x0 φm φp P.T p₀)
    (L : ∀ t, LeftProfile (fun y => P.Am y (P.x0 t) t 0) (φm (P.x0 t) t) (p₀ t) (fun ξ => Qm ξ t))
    (H : ∀ t, RightProfile (fun y => P.Ap y (P.x0 t) t 0) (φp (P.x0 t) t) (p₀ t) (fun ξ => Qp ξ t))
    (mpQ : ∀ ξ, Function.Periodic (Qm ξ) P.T) (ppQ : ∀ ξ, Function.Periodic (Qp ξ) P.T) (ph : Diplom.PhaseCondition P.Am P.Ap P.x0 φm φp) :
    ∃ C > 0, ∃ lam > 0, ∀ t x, (x ≤ 0 → |deriv (Qm x) t| ≤ C*Real.exp (-lam*|x|)) ∧ (0 ≤ x → |deriv (Qp x) t| ≤ C*Real.exp (-lam*|x|)) := by
  obtain ⟨k,hk,dec⟩ := physical_profile_decay h hx hAm hfm hum hAp hfp hup mp pp tr ph
  obtain ⟨R,hR,μ,hμ,sgn⟩ := physical_tail_sign h hx hAm hfm hum hAp hfp hup mp pp tr ph
  obtain ⟨K,hK,force⟩ := physical_forcing_bound h hx hAm hfm hum hAp hfp hup mp pp
  obtain ⟨C₀,hC,core⟩ := physical_core_bound h hx hAm hfm hum hAp hfp hup mp pp tr L H mpQ ppQ R hR
  obtain ⟨lm,lp⟩ := physical_time_laws h hx hAm hfm hum hAp hfp hup mp pp tr L H
  let a := fun t => φm (P.x0 t) t
  let b := fun t => φp (P.x0 t) t
  let A := fun y t => P.Am y (P.x0 t) t 0
  let B := fun y t => P.Ap y (P.x0 t) t 0
  have ml t : (P.x0 t,t) ∈ leftClosed P.x0 := ⟨(h.geometry.interface_inside t).1.le,le_rfl⟩
  have mr t : (P.x0 t,t) ∈ rightClosed P.x0 := ⟨le_rfl,(h.geometry.interface_inside t).2.le⟩
  have ar t : a t ∈ Icc P.stateLo P.stateHi := h.range_m _ (ml t)
  have br t : b t ∈ Icc P.stateLo P.stateHi := h.range_p _ (mr t)
  have pr t : p₀ t ∈ Ioo (a t) (b t) := tr.in_interval t
  have rm t x (hx : x ≤ 0) : a t + Qm x t ∈ Icc P.stateLo P.stateHi := by
    obtain ⟨v,z⟩ := (L t).amplitude x hx; change Qm x t ≤ p₀ t - a t at z
    exact ⟨by linarith [(ar t).1],by linarith [(pr t).2,(br t).2]⟩
  have rp t x (hx : 0 ≤ x) : b t + Qp x t ∈ Icc P.stateLo P.stateHi := by
    obtain ⟨v,z⟩ := (H t).amplitude x hx; change p₀ t - b t ≤ Qp x t at v
    exact ⟨by linarith [(pr t).1,(ar t).1],by linarith [(br t).2]⟩
  let g := fun q : ℝ × ℝ => (q.1,P.x0 q.2,q.2)
  have hg : ContDiff ℝ 3 g := contDiff_fst.prodMk ((hx.comp contDiff_snd).prodMk contDiff_snd)
  obtain ⟨C,hC',lam,hl,_,hb⟩ := two_tails (Vm := fun x => deriv (Qm x)) (Vp := fun x => deriv (Qp x))
    (am := fun x t => A (a t+Qm x t) t) (ap := fun x t => B (b t+Qp x t) t)
    (Sm := fun x t => forcing A a t (a t+Qm x t)) (Sp := fun x t => forcing B b t (b t+Qp x t))
    hR hμ hk (mul_nonneg hK (sub_nonneg.mpr (state_interval_nondegenerate h).le)) hC (by
      intro t x hneg
      simpa only [forcing,add_assoc] using law_at_nonzero hneg.ne (lm _ (by linarith)) (state_interval_nondegenerate h)
        (hAm.comp hg.contDiffOn (fun q hq => ⟨hq.1,ml q.2⟩)) (left_trace_c3 h hx hAm hfm hum) ar t (rm t x hneg.le)) (by
      intro t x hpos
      simpa only [forcing,add_assoc] using law_at_nonzero hpos.ne' (lp _ (by linarith)) (state_interval_nondegenerate h)
        (hAp.comp hg.contDiffOn (fun q hq => ⟨hq.1,mr q.2⟩)) (right_trace_c3 h hx hAp hfp hup) br t (rp t x hpos.le))
    (fun t => (sgn t _ _ (L t) (H t)).1) (fun t => (sgn t _ _ (L t) (H t)).2) (by
      intro t x hx; have h0 : x ≤ 0 := by linarith
      have f := (force t _ (rm t x h0)).1
      change |forcing A a t (a t+Qm x t)| ≤ K*|a t+Qm x t-a t| at f
      rw [add_sub_cancel_left] at f
      simpa only [abs_of_nonpos h0,neg_mul_neg,mul_assoc] using f.trans (mul_le_mul_of_nonneg_left ((dec t _ _ (L t) (H t)).1 x h0) hK)) (by
      intro t x hx; have h0 := hR.le.trans hx
      have f := (force t _ (rp t x h0)).2
      change |forcing B b t (b t+Qp x t)| ≤ K*|b t+Qp x t-b t| at f
      rw [add_sub_cancel_left] at f
      simpa only [abs_of_nonneg h0,mul_assoc] using f.trans (mul_le_mul_of_nonneg_left ((dec t _ _ (L t) (H t)).2 x h0) hK)) core
  exact ⟨C,hC',lam,hl,hb⟩
end DiplomPhysical.Pullback.TailComparison
namespace DiplomPhysical.Pullback.FirstLayerSource
open Set FirstJet ThirdCoefficients PhysicalRoot PhysicalPhase HalfDecay DiplomEngine.FirstOrderGeneral.Phase
def splitSource (xi slope corr speed au ax ae amp deltaA deltaF : ℝ) : ℝ :=
  (au*(xi*slope+corr)+ax*xi+ae-speed)*amp + deltaA*slope + deltaF
theorem corrected_source_split (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ)
    (ubar Q : ℕ → ℝ → ℝ → ℝ) (x₀ : ℝ → ℝ) (ξ t : ℝ)
    (hred : A (φ (x₀ t) t) (x₀ t) t 0 * Diplom.k1Phix φ x₀ t + f (φ (x₀ t) t) (x₀ t) t 0 = 0) :
    Diplom.k1QhDef3 A f φ ubar Q x₀ ξ t =
      splitSource ξ (Diplom.k1Phix φ x₀ t) (ubar 1 (x₀ t) t) (deriv x₀ t)
        (Diplom.k1dAu A φ Q x₀ ξ t) (Diplom.k1dAx A φ Q x₀ ξ t) (Diplom.k1dAe A φ Q x₀ ξ t)
        (Diplom.k1Uxi0 Q ξ t) (Diplom.k1A0 A φ Q x₀ ξ t - A (φ (x₀ t) t) (x₀ t) t 0)
        (Diplom.k1f0 f φ Q x₀ ξ t - f (φ (x₀ t) t) (x₀ t) t 0) := by
  unfold Diplom.k1QhDef3 Diplom.k1Known3 Diplom.k1Known2 Diplom.k1Known Diplom.k1V1reg splitSource
  linarith only [hred]
theorem physical_mode_bounds {P : EquationData} {φm φp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} (h : ReducedOnSides P φm φp)
    (hx : ContDiff ℝ 3 P.x0) (hAm : SliceC3 P.Am P.stateLo P.stateHi (leftClosed P.x0))
    (hfm : SliceC3 P.fm P.stateLo P.stateHi (leftClosed P.x0)) (hum : ContDiff ℝ 3 P.um)
    (hAp : SliceC3 P.Ap P.stateLo P.stateHi (rightClosed P.x0))
    (hfp : SliceC3 P.fp P.stateLo P.stateHi (rightClosed P.x0)) (hup : ContDiff ℝ 3 P.up)
    (mp : InterfacePeriodic P P.Am) (pp : InterfacePeriodic P P.Ap)
    (tr : Diplom.Transversality P.Am P.Ap P.x0 φm φp P.T p₀) (ph : Diplom.PhaseCondition P.Am P.Ap P.x0 φm φp) :
    ∃ C > 0, ∃ k > 0, ∀ t (Qm Qp : ℝ → ℝ),
      LeftProfile (fun y => P.Am y (P.x0 t) t 0) (φm (P.x0 t) t) (p₀ t) Qm →
      RightProfile (fun y => P.Ap y (P.x0 t) t 0) (φp (P.x0 t) t) (p₀ t) Qp →
      (∀ ξ ≤ 0, 0 < deriv Qm ξ ∧ deriv Qm ξ ≤ C*Real.exp (-k*|ξ|)) ∧
      (∀ ξ ≥ 0, 0 < deriv Qp ξ ∧ deriv Qp ξ ≤ C*Real.exp (-k*|ξ|)) := by
  obtain ⟨c,hc,M,hM,bd⟩ := physical_phase_bounds h hx hAm hfm hum hAp hfp hup mp pp tr ph
  obtain ⟨k,hk,dec⟩ := physical_profile_decay h hx hAm hfm hum hAp hfp hup mp pp tr ph
  refine ⟨M*(P.stateHi-P.stateLo),mul_pos hM (sub_pos.mpr (state_interval_nondegenerate h)),k,hk,?_⟩
  intro t Qm Qp L R
  obtain ⟨dm,dp⟩ := dec t Qm Qp L R
  constructor
  · intro ξ hξ
    obtain ⟨hl,hu⟩ := L.amplitude ξ hξ
    have H := (bd t (φm (P.x0 t) t + Qm ξ)).1 ⟨by linarith,by linarith⟩
    rw [add_sub_cancel_left] at H
    rw [(L.first_integral ξ hξ).deriv]
    refine ⟨(mul_pos hc hl).trans_le H.1,?_⟩
    have hb := dm ξ hξ
    rw [abs_of_pos hl] at hb
    simpa only [Diplom.FF,abs_of_nonpos hξ,neg_mul_neg,mul_assoc] using H.2.trans (mul_le_mul_of_nonneg_left hb hM.le)
  · intro ξ hξ
    obtain ⟨hl,hu⟩ := R.amplitude ξ hξ
    have H := (bd t (φp (P.x0 t) t + Qp ξ)).2 ⟨by linarith,by linarith⟩
    simp only [sub_add_eq_sub_sub,sub_self,zero_sub] at H
    rw [(R.first_integral ξ hξ).deriv]
    refine ⟨(mul_pos hc (neg_pos.mpr hu)).trans_le H.1,?_⟩
    have hb := dp ξ hξ
    rw [abs_of_neg hu] at hb
    simpa only [Diplom.FF,abs_of_nonneg hξ,mul_assoc] using H.2.trans (mul_le_mul_of_nonneg_left hb hM.le)
end DiplomPhysical.Pullback.FirstLayerSource
namespace DiplomPhysical.Pullback.LayerSourceJet
open Set FirstJet FirstLayerSource
theorem coeff_jets {A : Coeff} {l r E y x t : ℝ} {D : Set (ℝ × ℝ)} {S : Set ℝ}
    (h : ContDiffOn ℝ 1 (fun q : Point × ℝ => A q.1.1 q.1.2.1 q.1.2.2 q.2) ((Icc l r ×ˢ D) ×ˢ Icc 0 E))
    (hE : 0 < E) (hy : y ∈ Icc l r) (hx : x ∈ S) (hm : ∀ z ∈ S, (z,t) ∈ D) :
    HasDerivWithinAt (fun z => A z x t 0) (derivWithin (fun z => A z x t 0) (Icc l r) y) (Icc l r) y ∧
    HasDerivWithinAt (fun z => A y z t 0) (derivWithin (fun z => A y z t 0) S x) S x ∧
    HasDerivWithinAt (fun z => A y x t z) (derivWithin (fun z => A y x t z) (Icc 0 E) 0) (Icc 0 E) 0 := by
  have hz : (0:ℝ) ∈ Icc 0 E := ⟨le_rfl,hE.le⟩
  have h1 := h.comp (f := fun z : ℝ => ((z,x,t),0)) (by fun_prop) (s := Icc l r) (fun _ hq => ⟨⟨hq,hm x hx⟩,hz⟩)
  have h2 := h.comp (f := fun z : ℝ => ((y,z,t),0)) (by fun_prop) (s := S) (fun z hq => ⟨⟨hy,hm z hq⟩,hz⟩)
  have h3 := h.comp (f := fun z : ℝ => ((y,x,t),z)) (by fun_prop) (s := Icc 0 E) (fun _ hq => ⟨⟨hy,hm x hx⟩,hq⟩)
  exact ⟨(h1.differentiableOn one_ne_zero y hy).hasDerivWithinAt,(h2.differentiableOn one_ne_zero x hx).hasDerivWithinAt,(h3.differentiableOn one_ne_zero 0 hz).hasDerivWithinAt⟩
noncomputable def slope (A f : Coeff) (e x t : ℝ) := -f e x t 0 / A e x t 0
theorem closed_slope {P : EquationData} {A f : Coeff} {D : Set (ℝ × ℝ)} {g : ℝ → ℝ} {a b t : ℝ}
    (hA : SliceC1 A P.stateLo P.stateHi D) (hf : SliceC1 f P.stateLo P.stateHi D)
    (hs : ContinuousOn g (Icc a b)) (hm : ∀ x ∈ Icc a b, (x,t) ∈ D)
    (hr : ∀ x ∈ Icc a b, g x ∈ Icc P.stateLo P.stateHi) (hn : ∀ x ∈ Icc a b, A (g x) x t 0 ≠ 0)
    (ho : ∀ x ∈ Ioo a b, HasDerivAt g (slope A f (g x) x t) x) :
    ∀ x ∈ Icc a b, HasDerivWithinAt g (slope A f (g x) x t) (Icc a b) x := by
  have hg : ContinuousOn (fun x => (g x,x,t)) (Icc a b) := hs.prodMk (continuousOn_id.prodMk continuousOn_const)
  have maps : MapsTo (fun x => (g x,x,t)) (Icc a b) (Icc P.stateLo P.stateHi ×ˢ D) := fun x hx => ⟨hr x hx,hm x hx⟩
  exact FiniteInterval.within_derivative_of_interior hs (((hf.continuousOn.comp hg maps).neg).div (hA.continuousOn.comp hg maps) hn) ho
noncomputable def sideSource (A f : Coeff) (S Y : Set ℝ) (E e x t ξ v speed q Φ : ℝ) : ℝ :=
  let u := e+q
  splitSource ξ (slope A f e x t) v speed
    (derivWithin (fun z => A z x t 0) Y u) (derivWithin (fun z => A u z t 0) S x)
    (derivWithin (fun z => A u x t z) (Icc 0 E) 0) Φ
    (A u x t 0-A e x t 0) (f u x t 0-f e x t 0)
theorem sideSource_eq {A f : Coeff} {S Y : Set ℝ} {E e x t ξ v speed q Φ : ℝ} (hn : A e x t 0 ≠ 0) :
    let u := e+q
    let d := slope A f e x t
    sideSource A f S Y E e x t ξ v speed q Φ =
      (derivWithin (fun z => A z x t 0) Y u*(ξ*d+v) + ξ*derivWithin (fun z => A u z t 0) S x
      + derivWithin (fun z => A u x t z) (Icc 0 E) 0-speed)*Φ + A u x t 0*d + f u x t 0 := by
  have hred : A e x t 0*slope A f e x t + f e x t 0 = 0 := by unfold slope; field_simp; ring
  dsimp only [sideSource,splitSource]; linarith only [hred]
theorem left_trace_slope {P : EquationData} {φm φp : ℝ → ℝ → ℝ} (h : ReducedOnSides P φm φp)
    (hA : SliceC1 P.Am P.stateLo P.stateHi (leftClosed P.x0)) (hf : SliceC1 P.fm P.stateLo P.stateHi (leftClosed P.x0)) (t : ℝ) :
    HasDerivWithinAt (fun x => φm x t) (slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t) (Icc (-1) (P.x0 t)) (P.x0 t) := by
  exact closed_slope (P := P) hA hf (h.continuous_m t) (fun _ hx => hx) (fun x hx => h.range_m (x,t) hx)
    (fun x hx => (h.sign_m (x,t) hx).ne') (fun x hx => h.ode_m (x,t) hx) _ ⟨(h.geometry.interface_inside t).1.le,le_rfl⟩
theorem right_trace_slope {P : EquationData} {φm φp : ℝ → ℝ → ℝ} (h : ReducedOnSides P φm φp)
    (hA : SliceC1 P.Ap P.stateLo P.stateHi (rightClosed P.x0)) (hf : SliceC1 P.fp P.stateLo P.stateHi (rightClosed P.x0)) (t : ℝ) :
    HasDerivWithinAt (fun x => φp x t) (slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t) (Icc (P.x0 t) 1) (P.x0 t) := by
  exact closed_slope (P := P) hA hf (h.continuous_p t) (fun _ hx => hx) (fun x hx => h.range_p (x,t) hx)
    (fun x hx => (h.sign_p (x,t) hx).ne) (fun x hx => h.ode_p (x,t) hx) _ ⟨le_rfl,(h.geometry.interface_inside t).2.le⟩
end DiplomPhysical.Pullback.LayerSourceJet
namespace DiplomPhysical.Pullback.LayerSourceCurve
open Set FirstJet LayerSourceJet FirstLayerSource
theorem sampled_derivative {A : Coeff} {l r E δ x t ξ v : ℝ} {a : ℝ → ℝ} {S : Set ℝ} {D : Set (ℝ × ℝ)}
    (hA : ContDiffOn ℝ 1 (fun q : Point × ℝ => A q.1.1 q.1.2.1 q.1.2.2 q.2) ((Icc l r ×ˢ D) ×ˢ Icc 0 E))
    (hl : l < r) (hδ : 0 < δ) (hE : δ ≤ E) (hx : x ∈ S) (hs : UniqueDiffWithinAt ℝ S x)
    (hS : ∀ z ∈ S, (z,t) ∈ D) (ha : MapsTo a (Icc 0 δ) (Icc l r))
    (hpath : ∀ z ∈ Icc 0 δ, x + z*ξ ∈ S) (da : HasDerivWithinAt a v (Icc 0 δ) 0) :
    HasDerivWithinAt (fun z => A (a z) (x+z*ξ) t z)
      (derivWithin (fun u => A u x t 0) (Icc l r) (a 0)*v + derivWithin (fun z => A (a 0) z t 0) S x*ξ +
        derivWithin (fun z => A (a 0) x t z) (Icc 0 E) 0) (Icc 0 δ) 0 := by
  let Y := Icc l r
  let I := Icc (0:ℝ) E
  let K := (Y ×ˢ S) ×ˢ I
  let f := fun q : (ℝ × ℝ) × ℝ => A q.1.1 q.1.2 t q.2
  let u := a 0
  have h0 : (0:ℝ) ∈ Icc 0 δ := ⟨le_rfl,hδ.le⟩
  have hu : u ∈ Y := ha h0
  have he0 : (0:ℝ) ∈ I := ⟨le_rfl,hδ.le.trans hE⟩
  have hf : ContDiffOn ℝ 1 f K := hA.comp (f := fun q : (ℝ × ℝ) × ℝ => ((q.1.1,q.1.2,t),q.2))
    (by fun_prop) (fun q hq => ⟨⟨hq.1.1,hS _ hq.1.2⟩,hq.2⟩)
  let L := fderivWithin ℝ f K ((u,x),0)
  have H : HasFDerivWithinAt f L K ((u,x),0) := (hf.differentiableOn one_ne_zero _ ⟨⟨hu,hx⟩,he0⟩).hasFDerivWithinAt
  have du : HasDerivAt (fun z : ℝ => ((z,x),(0:ℝ))) ((1,0),0) u := ((hasDerivAt_id u).prodMk (hasDerivAt_const u x)).prodMk (hasDerivAt_const u 0)
  have dx : HasDerivAt (fun z : ℝ => ((u,z),(0:ℝ))) ((0,1),0) x := ((hasDerivAt_const x u).prodMk (hasDerivAt_id x)).prodMk (hasDerivAt_const x 0)
  have de : HasDerivAt (fun z : ℝ => ((u,x),z)) ((0,0),1) 0 := (hasDerivAt_const 0 (u,x)).prodMk (hasDerivAt_id 0)
  have U : HasDerivWithinAt (fun z => A z x t 0) (L ((1,0),0)) Y u := H.comp_hasDerivWithinAt_of_eq (l := f) u du.hasDerivWithinAt (fun _ hz => (show _ ∈ K from ⟨⟨hz,hx⟩,he0⟩)) rfl
  have X : HasDerivWithinAt (fun z => A u z t 0) (L ((0,1),0)) S x := H.comp_hasDerivWithinAt_of_eq (l := f) x dx.hasDerivWithinAt (fun _ hz => (show _ ∈ K from ⟨⟨hu,hz⟩,he0⟩)) rfl
  have E' : HasDerivWithinAt (fun z => A u x t z) (L ((0,0),1)) I 0 := H.comp_hasDerivWithinAt_of_eq (l := f) 0 de.hasDerivWithinAt (fun _ hz => (show _ ∈ K from ⟨⟨hu,hx⟩,hz⟩)) rfl
  have dl : HasDerivAt (fun z : ℝ => x+z*ξ) ξ 0 := by simpa using ((hasDerivAt_id (0:ℝ)).mul_const ξ).const_add x
  have Hpath := (da.prodMk dl.hasDerivWithinAt).prodMk (hasDerivWithinAt_id (s := Icc 0 δ) (x := (0:ℝ)))
  have mm : MapsTo (fun z => ((a z,x+z*ξ),z)) (Icc 0 δ) K := fun z hz => ⟨⟨ha hz,hpath z hz⟩,hz.1,hz.2.trans hE⟩
  have c : HasDerivWithinAt (fun z => A (a z) (x+z*ξ) t z) (L ((v,ξ),1)) (Icc 0 δ) 0 :=
    H.comp_hasDerivWithinAt_of_eq (l := f) 0 Hpath mm (by simp [u])
  have eqv : ((v,ξ),(1:ℝ)) = v • (((1:ℝ),0),(0:ℝ)) + ξ • (((0:ℝ),1),(0:ℝ)) + (((0:ℝ),0),(1:ℝ)) := by ext <;> simp
  rw [U.derivWithin (uniqueDiffOn_Icc hl _ hu),X.derivWithin hs,E'.derivWithin (uniqueDiffOn_Icc (hδ.trans_le hE) _ he0)]
  convert! c using 1
  rw [eqv,map_add,map_add,map_smul,map_smul]; simp [mul_comm]
end DiplomPhysical.Pullback.LayerSourceCurve
namespace DiplomPhysical.Pullback.LayerSourceCurve
open Set FirstJet LayerSourceJet FirstLayerSource
theorem sideSource_from_sample {A f : Coeff} {g : ℝ → ℝ} {l r E δ x t ξ q v speed Φ : ℝ} {S : Set ℝ} {D : Set (ℝ × ℝ)}
    (hA : ContDiffOn ℝ 1 (fun z : Point × ℝ => A z.1.1 z.1.2.1 z.1.2.2 z.2) ((Icc l r ×ˢ D) ×ˢ Icc 0 E))
    (hl : l < r) (hδ : 0 < δ) (hE : δ ≤ E) (hx : x ∈ S) (hs : UniqueDiffWithinAt ℝ S x) (hm : ∀ z ∈ S, (z,t) ∈ D)
    (mx : ∀ z ∈ Icc 0 δ, x + z*ξ ∈ S) (my : ∀ z ∈ Icc 0 δ, g (x+z*ξ)+q+z*v ∈ Icc l r)
    (hd : HasDerivWithinAt g (slope A f (g x) x t) S x) (hn : A (g x) x t 0 ≠ 0) :
    let curve := fun z => A (g (x+z*ξ)+q+z*v) (x+z*ξ) t z
    sideSource A f S (Icc l r) E (g x) x t ξ v speed q Φ =
      (derivWithin curve (Icc 0 δ) 0-speed)*Φ + A (g x+q) x t 0*slope A f (g x) x t + f (g x+q) x t 0 := by
  let a := fun z : ℝ => g (x+z*ξ)+q+z*v
  have hlin : HasDerivAt (fun z : ℝ => x+z*ξ) ξ 0 := by simpa using ((hasDerivAt_id (0:ℝ)).mul_const ξ).const_add x
  have dg := hd.comp_of_eq (0:ℝ) hlin.hasDerivWithinAt mx (by simp)
  have da : HasDerivWithinAt a (ξ*slope A f (g x) x t+v) (Icc 0 δ) 0 := by
    simpa [a,Function.comp_def,Pi.add_def,mul_comm] using (dg.add_const q).add (((hasDerivAt_id (0:ℝ)).mul_const v).hasDerivWithinAt)
  have H := (sampled_derivative hA hl hδ hE hx hs hm my mx da).derivWithin (uniqueDiffOn_Icc hδ 0 ⟨le_rfl,hδ.le⟩)
  dsimp only
  rw [sideSource_eq hn]
  simp only [zero_mul,add_zero] at H
  rw [H]; ring
end DiplomPhysical.Pullback.LayerSourceCurve
namespace DiplomPhysical.Pullback.SourceWindow
open Set Filter FirstJet LayerSourceJet LayerSourceCurve DiplomEngine.FirstOrderGeneral.Phase
open scoped Topology
theorem feasible_window {S : Set ℝ} {g : ℝ → ℝ} {x q ξ v E l r : ℝ} (hE : 0 < E)
    (hg : ContinuousWithinAt g S x) (hi : g x + q ∈ Ioo l r)
    (hs : ∀ᶠ z in 𝓝[≥] (0:ℝ), x+z*ξ ∈ S) :
    ∃ δ > 0, δ ≤ E ∧ ∀ z ∈ Icc 0 δ, x+z*ξ ∈ S ∧ g (x+z*ξ)+q+z*v ∈ Icc l r := by
  have hlin : Tendsto (fun z : ℝ => x+z*ξ) (𝓝[≥] 0) (𝓝 x) := by
    have hc : Continuous (fun z : ℝ => x+z*ξ) := by fun_prop
    simpa only [zero_mul,add_zero] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have ht := hg.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hlin,hs⟩)
  have ha : Tendsto (fun z : ℝ => g (x+z*ξ)+q+z*v) (𝓝[≥] 0) (𝓝 (g x+q)) := by
    have hz : Tendsto (fun z : ℝ => z*v) (𝓝[≥] 0) (𝓝 0) := by
      have hc : Continuous (fun z : ℝ => z*v) := by fun_prop
      simpa only [zero_mul] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [Function.comp_def,add_zero] using (ht.add_const q).add hz
  have hev := hs.and (ha.eventually (isOpen_Ioo.mem_nhds hi))
  obtain ⟨d,hd,hw⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hev
  refine ⟨min d E,lt_min hd hE,min_le_right _ _,?_⟩
  intro z hz
  have H := hw (show z ∈ Icc 0 d from ⟨hz.1,hz.2.trans (min_le_left _ _)⟩)
  exact ⟨H.1,Ioo_subset_Icc_self H.2⟩
theorem inward_left {a x ξ : ℝ} (ha : a < x) (hξ : ξ ≤ 0) : ∀ᶠ z in 𝓝[≥] (0:ℝ), x+z*ξ ∈ Icc a x := by
  have hc : Continuous (fun z : ℝ => x+z*ξ) := by fun_prop
  have hleft := (hc.continuousAt (x := 0)).eventually (Ioi_mem_nhds (show a < x+0*ξ by simpa using ha))
  filter_upwards [hleft.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hl hz
  exact ⟨hl.le, by linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ z from hz) hξ]⟩
theorem inward_right {b x ξ : ℝ} (hb : x < b) (hξ : 0 ≤ ξ) : ∀ᶠ z in 𝓝[≥] (0:ℝ), x+z*ξ ∈ Icc x b := by
  have hc : Continuous (fun z : ℝ => x+z*ξ) := by fun_prop
  have hright := (hc.continuousAt (x := 0)).eventually (Iio_mem_nhds (show x+0*ξ < b by simpa using hb))
  filter_upwards [hright.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hr hz
  exact ⟨by linarith [mul_nonneg (show 0 ≤ z from hz) hξ], hr.le⟩
theorem left_source_window {P : EquationData} {φm φp : ℝ → ℝ → ℝ} (h : ReducedOnSides P φm φp)
    {p t ξ v speed Φ E : ℝ} (hE : 0 < E) (hξ : ξ ≤ 0) (hp : p ∈ Ioo (φm (P.x0 t) t) (φp (P.x0 t) t))
    (hA : ContDiffOn ℝ 1 (fun z : Point × ℝ => P.Am z.1.1 z.1.2.1 z.1.2.2 z.2) ((Icc P.stateLo P.stateHi ×ˢ leftClosed P.x0) ×ˢ Icc 0 E))
    (hf : SliceC1 P.fm P.stateLo P.stateHi (leftClosed P.x0)) {Q : ℝ → ℝ}
    (H : LeftProfile (fun y => P.Am y (P.x0 t) t 0) (φm (P.x0 t) t) p Q) :
    let x := P.x0 t
    let e := φm x t
    let S := Icc (-1) (P.x0 t)
    let Y := Icc P.stateLo P.stateHi
    let u := fun z => φm (x+z*ξ) t + Q ξ + z*v
    ∃ δ > 0, δ ≤ E ∧ (∀ z ∈ Icc 0 δ, x+z*ξ ∈ S ∧ u z ∈ Y) ∧
      sideSource P.Am P.fm S Y E e x t ξ v speed (Q ξ) Φ =
        (derivWithin (fun z => P.Am (u z) (x+z*ξ) t z) (Icc 0 δ) 0 - speed)*Φ + P.Am (e+Q ξ) x t 0*slope P.Am P.fm e x t + P.fm (e+Q ξ) x t 0 := by
  have hm : (P.x0 t,t) ∈ leftClosed P.x0 := ⟨(h.geometry.interface_inside t).1.le,le_rfl⟩
  have hr : (P.x0 t,t) ∈ rightClosed P.x0 := ⟨le_rfl,(h.geometry.interface_inside t).2.le⟩
  obtain ⟨hlo,hhi⟩ := H.amplitude ξ hξ
  have hi : φm (P.x0 t) t + Q ξ ∈ Ioo P.stateLo P.stateHi := ⟨by linarith only [hlo,(h.range_m _ hm).1],by linarith only [hhi,(h.range_p _ hr).2,hp.2]⟩
  have hend : P.x0 t ∈ Icc (-1) (P.x0 t) := hm
  obtain ⟨δ,hδ,hδE,hwin⟩ := feasible_window (g := fun y => φm y t) (v := v) hE (h.continuous_m t _ hend) hi (inward_left (h.geometry.interface_inside t).1 hξ)
  refine ⟨δ,hδ,hδE,hwin,?_⟩
  exact sideSource_from_sample (g := fun y => φm y t) (A := P.Am) (f := P.fm) (x := P.x0 t) (t := t) (ξ := ξ) (q := Q ξ) (v := v) (speed := speed) (Φ := Φ) (D := leftClosed P.x0) hA (state_interval_nondegenerate h) hδ hδE hend
    (uniqueDiffOn_Icc (h.geometry.interface_inside t).1 _ hend) (fun _ hz => hz) (fun z hz => (hwin z hz).1) (fun z hz => (hwin z hz).2)
    (left_trace_slope h (sliceC1_of_data hE.le hA) hf t) (h.sign_m _ hm).ne'
theorem right_source_window {P : EquationData} {φm φp : ℝ → ℝ → ℝ} (h : ReducedOnSides P φm φp)
    {p t ξ v speed Φ E : ℝ} (hE : 0 < E) (hξ : 0 ≤ ξ) (hp : p ∈ Ioo (φm (P.x0 t) t) (φp (P.x0 t) t))
    (hA : ContDiffOn ℝ 1 (fun z : Point × ℝ => P.Ap z.1.1 z.1.2.1 z.1.2.2 z.2) ((Icc P.stateLo P.stateHi ×ˢ rightClosed P.x0) ×ˢ Icc 0 E))
    (hf : SliceC1 P.fp P.stateLo P.stateHi (rightClosed P.x0)) {Q : ℝ → ℝ}
    (H : RightProfile (fun y => P.Ap y (P.x0 t) t 0) (φp (P.x0 t) t) p Q) :
    let x := P.x0 t
    let e := φp x t
    let S := Icc (P.x0 t) 1
    let Y := Icc P.stateLo P.stateHi
    let u := fun z => φp (x+z*ξ) t + Q ξ + z*v
    ∃ δ > 0, δ ≤ E ∧ (∀ z ∈ Icc 0 δ, x+z*ξ ∈ S ∧ u z ∈ Y) ∧
      sideSource P.Ap P.fp S Y E e x t ξ v speed (Q ξ) Φ =
        (derivWithin (fun z => P.Ap (u z) (x+z*ξ) t z) (Icc 0 δ) 0 - speed)*Φ + P.Ap (e+Q ξ) x t 0*slope P.Ap P.fp e x t + P.fp (e+Q ξ) x t 0 := by
  have hm : (P.x0 t,t) ∈ leftClosed P.x0 := ⟨(h.geometry.interface_inside t).1.le,le_rfl⟩
  have hr : (P.x0 t,t) ∈ rightClosed P.x0 := ⟨le_rfl,(h.geometry.interface_inside t).2.le⟩
  obtain ⟨hlo,hhi⟩ := H.amplitude ξ hξ
  have hi : φp (P.x0 t) t + Q ξ ∈ Ioo P.stateLo P.stateHi := ⟨by linarith only [hlo,(h.range_m _ hm).1,hp.1],by linarith only [hhi,(h.range_p _ hr).2]⟩
  have hend : P.x0 t ∈ Icc (P.x0 t) 1 := hr
  obtain ⟨δ,hδ,hδE,hwin⟩ := feasible_window (g := fun y => φp y t) (v := v) hE (h.continuous_p t _ hend) hi (inward_right (h.geometry.interface_inside t).2 hξ)
  refine ⟨δ,hδ,hδE,hwin,?_⟩
  exact sideSource_from_sample (g := fun y => φp y t) (A := P.Ap) (f := P.fp) (x := P.x0 t) (t := t) (ξ := ξ) (q := Q ξ) (v := v) (speed := speed) (Φ := Φ) (D := rightClosed P.x0) hA (state_interval_nondegenerate h) hδ hδE hend
    (uniqueDiffOn_Icc (h.geometry.interface_inside t).2 _ hend) (fun _ hz => hz) (fun z hz => (hwin z hz).1) (fun z hz => (hwin z hz).2)
    (right_trace_slope h (sliceC1_of_data hE.le hA) hf t) (h.sign_p _ hr).ne
end DiplomPhysical.Pullback.SourceWindow
namespace DiplomPhysical.Pullback.RegularSideSolver
open Set FiniteInterval JointVariation ParameterDerivativeContract
open scoped Topology intervalIntegral
noncomputable def sol (a W h : ℝ → ℝ → ℝ) (b : ℝ) (x₀ : ℝ → ℝ) (s t : ℝ) : ℝ :=
  variation (fun z => -(x₀ t-b)*W z t/a z t) (fun z => (x₀ t-b)*h z t/a z t) 0 s
theorem solve_on_strip {a W h : ℝ → ℝ → ℝ} {b T : ℝ} {x₀ : ℝ → ℝ}
    (hT : 0 < T) (hx : Continuous x₀) (xp : Function.Periodic x₀ T)
    (ca : ContinuousOn (Function.uncurry a) strip) (cw : ContinuousOn (Function.uncurry W) strip)
    (ch : ContinuousOn (Function.uncurry h) strip) (hn : ∀ s ∈ spatialInterval, ∀ t, a s t ≠ 0)
    (per : ∀ s ∈ spatialInterval, Function.Periodic (a s) T ∧ Function.Periodic (W s) T ∧ Function.Periodic (h s) T) :
    let u := sol a W h b x₀
    (∀ t, u 0 t = 0) ∧ ContinuousOn (Function.uncurry u) strip ∧ (∀ s ∈ spatialInterval, Function.Periodic (u s) T) ∧
    (∀ t s, s ∈ spatialInterval → HasDerivWithinAt (fun z => u z t) ((x₀ t-b)*(h s t-W s t*u s t)/a s t) spatialInterval s) ∧
    ∃ C ≥ 0, ∀ t s, s ∈ spatialInterval → |u s t| ≤ C := by
  let A := fun s t => -(x₀ t-b)*W s t/a s t
  let B := fun s t => (x₀ t-b)*h s t/a s t
  let u := sol a W h b x₀
  have cL : ContinuousOn (fun p : ℝ × ℝ => x₀ p.2-b) strip := ((hx.comp continuous_snd).sub continuous_const).continuousOn
  have cA : ContinuousOn (Function.uncurry A) strip := (cL.neg.mul cw).div ca (fun p hp => hn p.1 hp.1 p.2)
  have cB : ContinuousOn (Function.uncurry B) strip := (cL.mul ch).div ca (fun p hp => hn p.1 hp.1 p.2)
  have slice {f : ℝ → ℝ → ℝ} (cf : ContinuousOn (Function.uncurry f) strip) (t : ℝ) : ContinuousOn (fun s => f s t) spatialInterval :=
    cf.comp (f := fun s => (s,t)) (continuousOn_id.prodMk continuousOn_const) (fun _ hs => ⟨hs,trivial⟩)
  have cE : ContinuousOn (fun p : ℝ × ℝ => factor (fun z => A z p.2) p.1) strip := Real.continuous_exp.comp_continuousOn (strip_primitive cA)
  have cQ := cB.div cE (fun p _ => (factor_pos _ p.1).ne')
  have cu : ContinuousOn (Function.uncurry u) strip := cE.mul (continuousOn_const.add (strip_primitive (f := fun z t => B z t / factor (fun y => A y t) z) cQ))
  have du (t s : ℝ) (hs : s ∈ spatialInterval) := variation_hasDerivWithinAt (slice cA t) (slice cB t) 0 s hs
  have up (s : ℝ) (hs : s ∈ spatialInterval) : Function.Periodic (u s) T := by
    intro t
    apply variation_unique (slice cA t) (slice cB t) (slice cu (t+T)) 0 (variation_initial _ _ 0) _ hs
    intro z hz
    have hz' := Ioo_subset_Icc_self hz
    have H := (du (t+T) z hz').hasDerivAt (Icc_mem_nhds hz.1 hz.2)
    change HasDerivAt (fun x => u x (t+T)) (A z (t+T) * u z (t+T) + B z (t+T)) z at H
    simpa only [A,B,xp t,(per z hz').1 t,(per z hz').2.1 t,(per z hz').2.2 t] using H
  refine ⟨fun _ => variation_initial _ _ 0,cu,up,?_,?_⟩
  · intro t s hs
    convert! du t s hs using 1
    change (x₀ t-b)*(h s t-W s t*u s t)/a s t = A s t*u s t+B s t
    dsimp only [A,B]; ring
  · have hK : IsCompact (spatialInterval ×ˢ Icc (0:ℝ) T) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (cu.mono (fun _ hp => ⟨hp.1,trivial⟩))
    refine ⟨max 0 M,le_max_left _ _,?_⟩
    intro t s hs
    obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico hT t 0
    have ht : t-k•T ∈ Icc (0:ℝ) T := ⟨hk.1,by simpa using hk.2.le⟩
    simpa only [Function.uncurry_apply_pair,Real.norm_eq_abs,(up s hs).sub_zsmul_eq] using (hM (s,t-k•T) ⟨hs,ht⟩).trans (le_max_right 0 M)
noncomputable def physical (a W h : ℝ → ℝ → ℝ) (b : ℝ) (x₀ : ℝ → ℝ) (x t : ℝ) :=
  sol a W h b x₀ ((x-b)/(x₀ t-b)) t
theorem physical_equation {a W h : ℝ → ℝ → ℝ} {b t : ℝ} {x₀ : ℝ → ℝ} (hn : x₀ t-b ≠ 0)
    (hs : ∀ s ∈ spatialInterval, HasDerivWithinAt (fun z => sol a W h b x₀ z t) ((x₀ t-b)*(h s t-W s t*sol a W h b x₀ s t)/a s t) spatialInterval s)
    {x : ℝ} (hx : (x-b)/(x₀ t-b) ∈ Ioo 0 1) :
    let s := (x-b)/(x₀ t-b)
    HasDerivAt (fun z => physical a W h b x₀ z t) ((h s t-W s t*physical a W h b x₀ x t)/a s t) x := by
  have H := (hs _ (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have Hx := H.comp x (((hasDerivAt_id x).sub_const b).div_const (x₀ t-b))
  convert! Hx using 1; unfold physical; field_simp
theorem physical_anchors (a W h : ℝ → ℝ → ℝ) (b : ℝ) (x₀ : ℝ → ℝ) (t : ℝ) (hn : x₀ t-b ≠ 0) :
    physical a W h b x₀ b t = 0 ∧ physical a W h b x₀ (x₀ t) t = sol a W h b x₀ 1 t := by
  simp [physical,sol,hn,variation_initial]
theorem trace_of_side_data {a W h : ℝ → ℝ → ℝ} {b T : ℝ} {x₀ : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hT : 0 < T) (hx : Continuous x₀) (xp : Function.Periodic x₀ T) (hL : ∀ t, x₀ t-b ≠ 0)
    (hm : ∀ s ∈ spatialInterval, ∀ t, (coordinate b x₀ s t,t) ∈ D)
    (ca : ContinuousOn (Function.uncurry a) D) (cw : ContinuousOn (Function.uncurry W) D) (ch : ContinuousOn (Function.uncurry h) D)
    (hn : ∀ p ∈ D, a p.1 p.2 ≠ 0)
    (per : ∀ p ∈ D, a p.1 (p.2+T) = a p.1 p.2 ∧ W p.1 (p.2+T) = W p.1 p.2 ∧ h p.1 (p.2+T) = h p.1 p.2) :
    let lift := fun (f : ℝ → ℝ → ℝ) s t => f (coordinate b x₀ s t) t
    let v := physical (lift a) (lift W) (lift h) b x₀
    (∀ t, v b t = 0) ∧ Function.Periodic (fun t => v (x₀ t) t) T ∧
    (∃ C ≥ 0, ∀ t, |v (x₀ t) t| ≤ C) ∧ ∀ x t, (x-b)/(x₀ t-b) ∈ Ioo 0 1 →
      HasDerivAt (fun y => v y t) ((h x t-W x t*v x t)/a x t) x := by
  let lift := fun (f : ℝ → ℝ → ℝ) s t => f (coordinate b x₀ s t) t
  let v := physical (lift a) (lift W) (lift h) b x₀
  let z := sol (lift a) (lift W) (lift h) b x₀
  have mapc : Continuous (fun q : ℝ × ℝ => (coordinate b x₀ q.1 q.2,q.2)) := by unfold coordinate; fun_prop
  have cont (f : ℝ → ℝ → ℝ) (hf : ContinuousOn (Function.uncurry f) D) : ContinuousOn (Function.uncurry (lift f)) strip :=
    hf.comp mapc.continuousOn (fun q hq => hm _ hq.1 _)
  have pp (s : ℝ) (hs : s ∈ spatialInterval) : Function.Periodic (lift a s) T ∧ Function.Periodic (lift W s) T ∧ Function.Periodic (lift h s) T := by
    have eqc (t : ℝ) : coordinate b x₀ s (t+T) = coordinate b x₀ s t := by simp only [coordinate,xp t]
    exact ⟨fun t => by simpa only [lift,eqc] using (per _ (hm s hs t)).1,fun t => by simpa only [lift,eqc] using (per _ (hm s hs t)).2.1,fun t => by simpa only [lift,eqc] using (per _ (hm s hs t)).2.2⟩
  obtain ⟨_,_,zp,ode,C,hC,H⟩ := solve_on_strip hT hx xp (cont a ca) (cont W cw) (cont h ch) (fun s hs t => hn _ (hm s hs t)) pp
  have ht (t : ℝ) : v (x₀ t) t = z 1 t := (physical_anchors _ _ _ _ _ _ (hL t)).2
  have one : (1:ℝ) ∈ spatialInterval := ⟨zero_le_one,le_rfl⟩
  refine ⟨fun t => (physical_anchors _ _ _ _ _ _ (hL t)).1,fun t => (ht _).trans (((zp 1 one) t).trans (ht t).symm),⟨C,hC,fun t => by change |v (x₀ t) t| ≤ C; rw [ht t]; exact H t 1 one⟩,?_⟩
  intro x t hs
  have eqx : coordinate b x₀ ((x-b)/(x₀ t-b)) t = x := by simp [coordinate,div_mul_cancel₀ _ (hL t)]
  simpa only [lift,eqx] using physical_equation (hL t) (ode t) hs
end DiplomPhysical.Pullback.RegularSideSolver
namespace DiplomPhysical.Pullback.SideJets
open Set FirstJet JointVariation ParameterDerivativeContract
open scoped Pointwise Topology
theorem uniqueDiff_side {D : Set (ℝ × ℝ)} {x₀ : ℝ → ℝ} {b : ℝ}
    (hd : ContDiff ℝ 1 x₀) (hn : ∀ t, x₀ t - b ≠ 0)
    (hm : ∀ s ∈ spatialInterval, ∀ t, (coordinate b x₀ s t,t) ∈ D)
    (hi : ∀ p ∈ D, (p.1-b)/(x₀ p.2-b) ∈ spatialInterval) : UniqueDiffOn ℝ D := by
  let F := fun p : ℝ × ℝ => (coordinate b x₀ p.1 p.2,p.2)
  let G := fun p : ℝ × ℝ => ((p.1-b)/(x₀ p.2-b),p.2)
  have cF : ContDiff ℝ 1 F := by dsimp [F,coordinate]; fun_prop
  have cG : ContDiff ℝ 1 G := ((contDiff_fst.sub contDiff_const).div ((hd.comp contDiff_snd).sub contDiff_const) (fun p => hn p.2)).prodMk contDiff_snd
  have df := cF.differentiable one_ne_zero
  have dg := cG.differentiable one_ne_zero
  have inv : F ∘ G = id := by ext p <;> simp [F,G,coordinate,div_mul_cancel₀ _ (hn _)]
  intro p hp
  have hcomp := fderiv_comp p (df (G p)) (dg p)
  rw [inv,fderiv_id] at hcomp
  have onto : Function.Surjective (fderiv ℝ F (G p)) := fun v => ⟨fderiv ℝ G p v, DFunLike.congr_fun hcomp.symm v⟩
  have hs : UniqueDiffOn ℝ strip := uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ
  have H := (df (G p)).hasFDerivAt.hasFDerivWithinAt.uniqueDiffWithinAt (hs (G p) ⟨hi p hp,trivial⟩) onto.denseRange
  have e := congrFun inv p
  exact (show F (G p) = p from e) ▸ H.mono (image_subset_iff.mpr (fun q hq => hm _ hq.1 _))
theorem uniqueDiff_left {P : EquationData} (g : PhysicalGeometry P) (hx : ContDiff ℝ 1 P.x0) : UniqueDiffOn ℝ (leftClosed P.x0) := by
  apply uniqueDiff_side (b := -1) hx (fun t => (sub_pos.mpr (g.interface_inside t).1).ne') (fun s hs t => coordinate_left_closed _ s t (g.interface_inside t).1 hs)
  intro p hp
  have hL := sub_pos.mpr (g.interface_inside p.2).1
  exact ⟨div_nonneg (sub_nonneg.mpr hp.1) hL.le,(div_le_one hL).mpr (sub_le_sub_right hp.2 _)⟩
theorem uniqueDiff_right {P : EquationData} (g : PhysicalGeometry P) (hx : ContDiff ℝ 1 P.x0) : UniqueDiffOn ℝ (rightClosed P.x0) := by
  apply uniqueDiff_side (b := 1) hx (fun t => (sub_neg.mpr (g.interface_inside t).2).ne) (fun s hs t => coordinate_right_closed _ s t (g.interface_inside t).2 hs)
  intro p hp
  have hL := sub_neg.mpr (g.interface_inside p.2).2
  exact ⟨div_nonneg_of_nonpos (sub_nonpos.mpr hp.2) hL.le,(div_le_one_of_neg hL).mpr (sub_le_sub_right hp.1 _)⟩
theorem direction_shift {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {D : Set V} {f : V → ℝ} {a : V}
    (ha : ∀ p, p+a ∈ D ↔ p ∈ D) (hf : ∀ p ∈ D, f (p+a) = f p) (v : V) :
    ∀ p ∈ D, direction D f v (p+a) = direction D f v p := by
  have e : a +ᵥ D = D := by
    rw [← image_vadd]
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩; simpa [vadd_eq_add,add_comm] using (ha q).2 hq
    · intro hp
      refine ⟨p-a,(ha _).1 (by simpa using hp),?_⟩
      simp [vadd_eq_add]
  intro p hp
  unfold direction
  rw [← e,← fderivWithin_comp_add_right, e]
  exact DFunLike.congr_fun (fderivWithin_congr hf (hf p hp)) v
end DiplomPhysical.Pullback.SideJets
namespace DiplomPhysical.Pullback.SideJets
open Set Filter
open scoped Topology
theorem left_nhds {x₀ : ℝ → ℝ} (hx : Continuous x₀) {p : ℝ × ℝ} (hp : p ∈ leftOpen x₀) : leftClosed x₀ ∈ 𝓝 p := by
  have ho : IsOpen (leftOpen x₀) := (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst (hx.comp continuous_snd))
  exact mem_of_superset (ho.mem_nhds hp) (fun _ h => ⟨h.1.le,h.2.le⟩)
theorem right_nhds {x₀ : ℝ → ℝ} (hx : Continuous x₀) {p : ℝ × ℝ} (hp : p ∈ rightOpen x₀) : rightClosed x₀ ∈ 𝓝 p := by
  have ho : IsOpen (rightOpen x₀) := (isOpen_lt (hx.comp continuous_snd) continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
  exact mem_of_superset (ho.mem_nhds hp) (fun _ h => ⟨h.1.le,h.2.le⟩)
theorem interior_partials {D : Set (ℝ × ℝ)} {g : ℝ → ℝ → ℝ} {p : ℝ × ℝ} (hp : D ∈ 𝓝 p)
    (hg : DifferentiableOn ℝ (Function.uncurry g) D) :
    HasDerivAt (fun x => g x p.2) (direction D (Function.uncurry g) (1,0) p) p.1 ∧
    HasDerivAt (fun t => g p.1 t) (direction D (Function.uncurry g) (0,1) p) p.2 := by
  have H := ((hg p (mem_of_mem_nhds hp)).hasFDerivWithinAt).hasFDerivAt hp
  exact ⟨H.comp_hasDerivAt_of_eq (l := Function.uncurry g) p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)) rfl,H.comp_hasDerivAt_of_eq (l := Function.uncurry g) p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)) rfl⟩
theorem interior_second {D : Set (ℝ × ℝ)} {g : ℝ → ℝ → ℝ} {p : ℝ × ℝ} (hp : D ∈ 𝓝 p)
    (hu : UniqueDiffOn ℝ D) (hg : ContDiffOn ℝ 2 (Function.uncurry g) D) :
    HasDerivAt (fun x => dx g x p.2) (direction D (direction D (Function.uncurry g) (1,0)) (1,0) p) p.1 := by
  let d := direction D (Function.uncurry g) (1,0)
  have hd := (direction_smooth (n := 1) hu hg ((1,0) : ℝ × ℝ)).differentiableOn one_ne_zero
  have H := (interior_partials (g := fun x t => d (x,t)) hp hd).1
  apply H.congr_of_eventuallyEq
  have hi : interior D ∈ 𝓝 p := interior_mem_nhds.mpr hp
  have hc : Continuous (fun x : ℝ => (x,p.2)) := continuous_id.prodMk continuous_const
  filter_upwards [hc.continuousAt.preimage_mem_nhds hi] with x hx
  exact (interior_partials (g := g) (mem_interior_iff_mem_nhds.mp hx) (hg.differentiableOn (by norm_num))).1.deriv
end DiplomPhysical.Pullback.SideJets
namespace DiplomPhysical.Pullback.RegularData
open Set FirstJet SideJets
def graph (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : BoxPoint := ((g p,p),0)
def weightA (A : Coeff) (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := full A (graph g p)
noncomputable def weightW (A f : Coeff) (K : Set BoxPoint) (D : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
  direction K (full A) ((1,0,0),0) (graph g p) * direction D g (1,0) p + direction K (full f) ((1,0,0),0) (graph g p)
noncomputable def source (A f : Coeff) (K : Set BoxPoint) (D : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
  direction D (direction D g (1,0)) (1,0) p - direction D g (0,1) p - direction K (full A) (0,1) (graph g p) * direction D g (1,0) p - direction K (full f) (0,1) (graph g p)
theorem data_continuous {l r E : ℝ} {D : Set (ℝ × ℝ)} {A f : Coeff} {g : ℝ × ℝ → ℝ}
    (hl : l < r) (hE : 0 < E) (hu : UniqueDiffOn ℝ D) (hg : ContDiffOn ℝ 2 g D) (hr : MapsTo g D (Icc l r))
    (hA : ContDiffOn ℝ 1 (full A) (box l r E D)) (hf : ContDiffOn ℝ 1 (full f) (box l r E D)) :
    let K := box l r E D
    ContinuousOn (weightA A g) D ∧ ContinuousOn (weightW A f K D g) D ∧ ContinuousOn (source A f K D g) D := by
  let K := box l r E D
  have uK : UniqueDiffOn ℝ K := ((uniqueDiffOn_Icc hl).prod hu).prod (uniqueDiffOn_Icc hE)
  have cg : ContinuousOn (graph g) D := (hg.continuousOn.prodMk continuousOn_id).prodMk continuousOn_const
  have mg : MapsTo (graph g) D K := fun p hp => ⟨⟨hr hp,hp⟩,le_rfl,hE.le⟩
  have dc {B : Coeff} (hb : ContDiffOn ℝ 1 (full B) K) (v : BoxPoint) := ((direction_smooth (n := 0) uK hb v).continuousOn).comp cg mg
  have dx := direction_smooth (n := 1) hu hg ((1,0):ℝ × ℝ)
  have dt := direction_smooth (n := 1) hu hg ((0,1):ℝ × ℝ)
  have dxx := direction_smooth (n := 0) hu dx ((1,0):ℝ × ℝ)
  exact ⟨hA.continuousOn.comp cg mg,((dc hA _).mul dx.continuousOn).add (dc hf _),((dxx.continuousOn.sub dt.continuousOn).sub ((dc hA _).mul dx.continuousOn)).sub (dc hf _)⟩
theorem data_periodic {l r E T : ℝ} {D : Set (ℝ × ℝ)} {A f : Coeff} {g : ℝ × ℝ → ℝ}
    (hE : 0 ≤ E) (hd : ∀ p : ℝ × ℝ, (p.1,p.2+T) ∈ D ↔ p ∈ D)
    (hg : ∀ p ∈ D, g (p.1,p.2+T) = g p) (hr : MapsTo g D (Icc l r))
    (hA : PeriodicData A l r E T D) (hf : PeriodicData f l r E T D) :
    let K := box l r E D
    ∀ p ∈ D, weightA A g (p.1,p.2+T) = weightA A g p ∧ weightW A f K D g (p.1,p.2+T) = weightW A f K D g p ∧ source A f K D g (p.1,p.2+T) = source A f K D g p := by
  let K := box l r E D
  let a : ℝ × ℝ := (0,T)
  let b : BoxPoint := ((0,0,T),0)
  have e (p : ℝ × ℝ) : p+a = (p.1,p.2+T) := by ext <;> simp [a]
  have eb (z : BoxPoint) : z+b = ((z.1.1,z.1.2.1,z.1.2.2+T),z.2) := by ext <;> simp [b]
  have da (p : ℝ × ℝ) : p+a ∈ D ↔ p ∈ D := e p ▸ hd p
  have db (z : BoxPoint) : z+b ∈ K ↔ z ∈ K := by
    rw [eb]; exact and_congr (and_congr_right (fun _ => hd z.1.2)) Iff.rfl
  have pg : ∀ p ∈ D, g (p+a) = g p := fun p hp => e p ▸ hg p hp
  have pd (v) := direction_shift da pg v
  have pdd := direction_shift da (pd (1,0)) (1,0)
  have pb {B : Coeff} (hb : PeriodicData B l r E T D) : ∀ z ∈ K, full B (z+b) = full B z := fun z hz => eb z ▸ hb z hz
  dsimp only
  intro p hp
  have gz : graph g p ∈ K := ⟨⟨hr hp,hp⟩,le_rfl,hE⟩
  have ge : graph g (p.1,p.2+T) = graph g p + b := by rw [eb]; simp only [graph,hg p hp]
  simp only [weightA,weightW,source,ge]
  have dq {B : Coeff} (hb : PeriodicData B l r E T D) (v : BoxPoint) : direction (box l r E D) (full B) v (graph g p+b) = direction (box l r E D) (full B) v (graph g p) := direction_shift db (pb hb) v _ gz
  simp only [pb hA _ gz,dq hA,dq hf,← e p,pd _ p hp,pdd p hp,and_self]
end DiplomPhysical.Pullback.RegularData
namespace DiplomPhysical.Pullback.RegularData
open scoped ContDiff
open Set SideJets FirstJet SecondCoefficients JointCTwo ParameterDerivativeContract RegularSideSolver
noncomputable def correction (A f : Coeff) (K : Set BoxPoint) (D : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ) (b : ℝ) (x₀ : ℝ → ℝ) :=
  let lift := fun (F : ℝ × ℝ → ℝ) s t => F (coordinate b x₀ s t,t)
  physical (lift (weightA A g)) (lift (weightW A f K D g)) (lift (source A f K D g)) b x₀
def Solves (A f : Coeff) (K : Set BoxPoint) (D : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ) (b T : ℝ) (x₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :=
  (∀ t, u b t = 0) ∧ Function.Periodic (fun t => u (x₀ t) t) T ∧ (∃ C ≥ 0, ∀ t, |u (x₀ t) t| ≤ C) ∧
    ∀ x t, (x-b)/(x₀ t-b) ∈ Ioo 0 1 → HasDerivAt (fun y => u y t) ((source A f K D g (x,t) - weightW A f K D g (x,t)*u x t)/weightA A g (x,t)) x
theorem correction_solves {l r E T b : ℝ} {D : Set (ℝ × ℝ)} {A f : Coeff} {g : ℝ × ℝ → ℝ} {x₀ : ℝ → ℝ}
    (hl : l < r) (hE : 0 < E) (hT : 0 < T) (hx : Continuous x₀) (xp : Function.Periodic x₀ T) (hL : ∀ t, x₀ t-b ≠ 0)
    (hm : ∀ s ∈ spatialInterval, ∀ t, (coordinate b x₀ s t,t) ∈ D) (ud : UniqueDiffOn ℝ D)
    (hd : ∀ p : ℝ × ℝ, (p.1,p.2+T) ∈ D ↔ p ∈ D) (hg : ContDiffOn ℝ 2 g D) (pg : ∀ p ∈ D, g (p.1,p.2+T) = g p)
    (hr : MapsTo g D (Icc l r)) (hn : ∀ p ∈ D, weightA A g p ≠ 0)
    (hA : ContDiffOn ℝ 1 (full A) (box l r E D)) (hf : ContDiffOn ℝ 1 (full f) (box l r E D))
    (pA : PeriodicData A l r E T D) (pf : PeriodicData f l r E T D) :
    Solves A f (box l r E D) D g b T x₀ (correction A f (box l r E D) D g b x₀) := by
  obtain ⟨ca,cw,ch⟩ := data_continuous hl hE ud hg hr hA hf
  exact trace_of_side_data (a := Function.curry (weightA A g)) (W := Function.curry (weightW A f _ D g)) (h := Function.curry (source A f _ D g)) hT hx xp hL hm ca cw ch hn (data_periodic hE.le hd pg hr pA pf)
theorem left_correction {P : EquationData} {φm φp : ℝ → ℝ → ℝ} {E : ℝ} (h : ReducedOnSides P φm φp)
    (hE : 0 < E) (hx : ContDiff ℝ 2 P.x0) (hb : ContDiff ℝ 2 P.um)
    (hA : ContDiffOn ℝ 2 (full P.Am) (box P.stateLo P.stateHi E (leftClosed P.x0)))
    (hf : ContDiffOn ℝ 2 (full P.fm) (box P.stateLo P.stateHi E (leftClosed P.x0)))
    (pA : PeriodicData P.Am P.stateLo P.stateHi E P.T (leftClosed P.x0)) (pf : PeriodicData P.fm P.stateLo P.stateHi E P.T (leftClosed P.x0)) :
    let D := leftClosed P.x0
    let K := box P.stateLo P.stateHi E D
    let g := Function.uncurry φm
    Solves P.Am P.fm K D g (-1) P.T P.x0 (correction P.Am P.fm K D g (-1) P.x0) := by
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have hg := left_physical_c2 h hx (sliceC2_of_data hE.le hA) (sliceC2_of_data hE.le hf) hb
  exact correction_solves (state_interval_nondegenerate h) hE h.geometry.period_pos hx.continuous h.geometry.interface_periodic
    (fun t => (sub_pos.mpr (h.geometry.interface_inside t).1).ne') (fun s hs t => coordinate_left_closed _ s t (h.geometry.interface_inside t).1 hs)
    (uniqueDiff_left h.geometry (hx.of_le h12)) (fun p => by simp only [leftClosed,mem_ofPred_eq,h.geometry.interface_periodic]) hg h.periodic_m
    (fun _ hp => h.range_m _ hp) (fun p hp => (h.sign_m p hp).ne') (hA.of_le h12) (hf.of_le h12) pA pf
theorem right_correction {P : EquationData} {φm φp : ℝ → ℝ → ℝ} {E : ℝ} (h : ReducedOnSides P φm φp)
    (hE : 0 < E) (hx : ContDiff ℝ 2 P.x0) (hb : ContDiff ℝ 2 P.up)
    (hA : ContDiffOn ℝ 2 (full P.Ap) (box P.stateLo P.stateHi E (rightClosed P.x0)))
    (hf : ContDiffOn ℝ 2 (full P.fp) (box P.stateLo P.stateHi E (rightClosed P.x0)))
    (pA : PeriodicData P.Ap P.stateLo P.stateHi E P.T (rightClosed P.x0)) (pf : PeriodicData P.fp P.stateLo P.stateHi E P.T (rightClosed P.x0)) :
    let D := rightClosed P.x0
    let K := box P.stateLo P.stateHi E D
    let g := Function.uncurry φp
    Solves P.Ap P.fp K D g (1) P.T P.x0 (correction P.Ap P.fp K D g (1) P.x0) := by
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have hg := right_physical_c2 h hx (sliceC2_of_data hE.le hA) (sliceC2_of_data hE.le hf) hb
  exact correction_solves (state_interval_nondegenerate h) hE h.geometry.period_pos hx.continuous h.geometry.interface_periodic
    (fun t => (sub_neg.mpr (h.geometry.interface_inside t).2).ne) (fun s hs t => coordinate_right_closed _ s t (h.geometry.interface_inside t).2 hs)
    (uniqueDiff_right h.geometry (hx.of_le h12)) (fun p => by simp only [rightClosed,mem_ofPred_eq,h.geometry.interface_periodic]) hg h.periodic_p
    (fun _ hp => h.range_p _ hp) (fun p hp => (h.sign_p p hp).ne) (hA.of_le h12) (hf.of_le h12) pA pf
end DiplomPhysical.Pullback.RegularData
namespace DiplomPhysical.Pullback.InterfaceJets
open Set FirstJet RegularData SideJets
theorem actual_slices {A : Coeff} {l r E x t y : ℝ} {D : Set (ℝ × ℝ)} {S : Set ℝ}
    (hA : ContDiffOn ℝ 1 (full A) (box l r E D)) (hl : l < r) (hE : 0 < E) (hy : y ∈ Icc l r)
    (hx : x ∈ S) (hu : UniqueDiffWithinAt ℝ S x) (hm : ∀ z ∈ S, (z,t) ∈ D) :
    let K := box l r E D
    let p : BoxPoint := ((y,x,t),0)
    derivWithin (fun z => A z x t 0) (Icc l r) y = direction K (full A) ((1,0,0),0) p ∧
    derivWithin (fun z => A y z t 0) S x = direction K (full A) ((0,1,0),0) p ∧
    derivWithin (fun z => A y x t z) (Icc 0 E) 0 = direction K (full A) (0,1) p := by
  let K := box l r E D
  let p : BoxPoint := ((y,x,t),0)
  have he : (0:ℝ) ∈ Icc 0 E := ⟨le_rfl,hE.le⟩
  have H := (hA.differentiableOn one_ne_zero p ⟨⟨hy,hm x hx⟩,he⟩).hasFDerivWithinAt
  have du := ((hasDerivAt_id y).prodMk (hasDerivAt_const y (x,t))).prodMk (hasDerivAt_const y (0:ℝ))
  have dx := ((hasDerivAt_const x y).prodMk ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))).prodMk (hasDerivAt_const x (0:ℝ))
  have de := (hasDerivAt_const (0:ℝ) (y,x,t)).prodMk (hasDerivAt_id (0:ℝ))
  have U : HasDerivWithinAt (fun z => A z x t 0) (direction K (full A) ((1,0,0),0) p) (Icc l r) y := H.comp_hasDerivWithinAt_of_eq (l := full A) y du.hasDerivWithinAt (fun _ hz => (show _ ∈ K from ⟨⟨hz,hm x hx⟩,he⟩)) rfl
  have X : HasDerivWithinAt (fun z => A y z t 0) (direction K (full A) ((0,1,0),0) p) S x := H.comp_hasDerivWithinAt_of_eq (l := full A) x dx.hasDerivWithinAt (fun z hz => (show _ ∈ K from ⟨⟨hy,hm z hz⟩,he⟩)) rfl
  have B : HasDerivWithinAt (fun z => A y x t z) (direction K (full A) (0,1) p) (Icc 0 E) 0 := H.comp_hasDerivWithinAt_of_eq (l := full A) 0 de.hasDerivWithinAt (fun _ hz => (show _ ∈ K from ⟨⟨hy,hm x hx⟩,hz⟩)) rfl
  exact ⟨U.derivWithin (uniqueDiffOn_Icc hl y hy),X.derivWithin hu,B.derivWithin (uniqueDiffOn_Icc hE 0 he)⟩
theorem phase_bound {F : ℝ → ℝ → ℝ} {l r T : ℝ} (hT : 0 < T)
    (hc : ContinuousOn (Function.uncurry F) (Icc l r ×ˢ univ)) (hp : ∀ y ∈ Icc l r, Function.Periodic (F y) T) :
    ∃ C ≥ 0, ∀ y ∈ Icc l r, ∀ t, |F y t| ≤ C := by
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod (isCompact_Icc (a := (0:ℝ)) (b := T))).exists_bound_of_continuousOn (hc.mono (fun _ h => ⟨h.1,trivial⟩))
  refine ⟨max 0 M,le_max_left _ _,?_⟩
  intro y hy t
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico hT t 0
  have ht : t-k•T ∈ Icc (0:ℝ) T := ⟨hk.1,by simpa using hk.2.le⟩
  simpa only [Function.uncurry_apply_pair,Real.norm_eq_abs,(hp y hy).sub_zsmul_eq] using (hM (y,t-k•T) ⟨hy,ht⟩).trans (le_max_right 0 M)
theorem direction_bound {A : Coeff} {l r E T : ℝ} {D : Set (ℝ × ℝ)} {x₀ : ℝ → ℝ} (v : BoxPoint)
    (hl : l < r) (hE : 0 < E) (hT : 0 < T) (hx : Continuous x₀) (px : Function.Periodic x₀ T)
    (hu : UniqueDiffOn ℝ D) (hi : ∀ t, (x₀ t,t) ∈ D) (hd : ∀ p : ℝ × ℝ, (p.1,p.2+T) ∈ D ↔ p ∈ D)
    (hA : ContDiffOn ℝ 1 (full A) (box l r E D)) (pa : PeriodicData A l r E T D) :
    ∃ C ≥ 0, ∀ y ∈ Icc l r, ∀ t, |direction (box l r E D) (full A) v ((y,x₀ t,t),0)| ≤ C := by
  let K := box l r E D
  let z := fun p : ℝ × ℝ => ((p.1,x₀ p.2,p.2),(0:ℝ))
  have uk : UniqueDiffOn ℝ K := ((uniqueDiffOn_Icc hl).prod hu).prod (uniqueDiffOn_Icc hE)
  have hm : MapsTo z (Icc l r ×ˢ univ) K := fun p hp => ⟨⟨hp.1,hi p.2⟩,le_rfl,hE.le⟩
  apply phase_bound hT (F := fun y t => direction K (full A) v (z (y,t)))
  · exact (direction_smooth (n := 0) uk hA v).continuousOn.comp (by dsimp [z]; fun_prop) hm
  · intro y hy t
    let b : BoxPoint := ((0,0,T),0)
    have eb (q : BoxPoint) : q+b = ((q.1.1,q.1.2.1,q.1.2.2+T),q.2) := by ext <;> simp [b]
    have db (q : BoxPoint) : q+b ∈ K ↔ q ∈ K := by rw [eb]; exact and_congr (and_congr_right (fun _ => hd q.1.2)) Iff.rfl
    have eqz : z (y,t+T) = z (y,t)+b := by rw [eb]; simp [z,px t]
    change direction K (full A) v (z (y,t+T)) = direction K (full A) v (z (y,t))
    rw [eqz]
    exact direction_shift db (fun q hq => eb q ▸ pa q hq) v _ (hm (show (y,t) ∈ _ from ⟨hy,trivial⟩))
end DiplomPhysical.Pullback.InterfaceJets
namespace DiplomPhysical.Pullback.InterfaceJets
open Set FirstJet RegularData SideJets
theorem slice_bounds {A : Coeff} {l r E T : ℝ} {D : Set (ℝ × ℝ)} {S : ℝ → Set ℝ} {x₀ : ℝ → ℝ}
    (hl : l < r) (hE : 0 < E) (hT : 0 < T) (hx : Continuous x₀) (px : Function.Periodic x₀ T)
    (hu : UniqueDiffOn ℝ D) (hs : ∀ t, x₀ t ∈ S t) (us : ∀ t, UniqueDiffWithinAt ℝ (S t) (x₀ t)) (hm : ∀ t z, z ∈ S t → (z,t) ∈ D)
    (hd : ∀ p : ℝ × ℝ, (p.1,p.2+T) ∈ D ↔ p ∈ D) (hA : ContDiffOn ℝ 1 (full A) (box l r E D)) (pa : PeriodicData A l r E T D) :
    ∃ C ≥ 0, ∀ t y, y ∈ Icc l r →
      |derivWithin (fun z => A z (x₀ t) t 0) (Icc l r) y| ≤ C ∧ |derivWithin (fun z => A y z t 0) (S t) (x₀ t)| ≤ C ∧
      |derivWithin (fun z => A y (x₀ t) t z) (Icc 0 E) 0| ≤ C ∧ ∀ e ∈ Icc l r, |A y (x₀ t) t 0 - A e (x₀ t) t 0| ≤ C*|y-e| := by
  have bd (v) := direction_bound v hl hE hT hx px hu (fun t => hm t _ (hs t)) hd hA pa
  obtain ⟨U,hU,bU⟩ := bd ((1,0,0),0)
  obtain ⟨X,hX,bX⟩ := bd ((0,1,0),0)
  obtain ⟨B,hB,bB⟩ := bd (0,1)
  have ids (t y : ℝ) (hy : y ∈ Icc l r) := actual_slices hA hl hE hy (hs t) (us t) (hm t)
  have u (t y : ℝ) (hy : y ∈ Icc l r) : |derivWithin (fun z => A z (x₀ t) t 0) (Icc l r) y| ≤ U := (ids t y hy).1 ▸ bU y hy t
  refine ⟨U+X+B,by positivity,?_⟩
  intro t y hy
  obtain ⟨_,xx,ee⟩ := ids t y hy
  refine ⟨by linarith [u t y hy],by rw [xx]; linarith [bX y hy t],by rw [ee]; linarith [bB y hy t],?_⟩
  intro e he
  have derivs (z : ℝ) (hz : z ∈ Icc l r) := (LayerSourceJet.coeff_jets hA hE hz (hs t) (hm t)).1
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le derivs (fun z hz => by simpa only [Real.norm_eq_abs] using u t z hz) (convex_Icc l r) he hy
  exact (show |A y (x₀ t) t 0-A e (x₀ t) t 0| ≤ U*|y-e| from H).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
end DiplomPhysical.Pullback.InterfaceJets
namespace DiplomPhysical.Pullback.WeightedSource
open FirstLayerSource LayerSourceJet
theorem absorb_linear {k : ℝ} (hk : 0 < k) (ξ : ℝ) :
    (1+|ξ|)*Real.exp (-k*|ξ|) ≤ (1+2/k)*Real.exp (-(k/2)*|ξ|) := by
  have h := Real.add_one_le_exp ((k/2)*|ξ|)
  have e : 1 ≤ Real.exp (k/2*|ξ|) := Real.one_le_exp (by positivity)
  have hx : |ξ| ≤ 2/k * Real.exp (k/2*|ξ|) := by
    calc |ξ| = 2/k * ((k/2)*|ξ|) := by field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have H := mul_le_mul_of_nonneg_right (show 1+|ξ| ≤ (1+2/k)*Real.exp (k/2*|ξ|) by nlinarith only [e,hx]) (Real.exp_pos (-k*|ξ|)).le
  convert! H using 1
  rw [mul_assoc,← Real.exp_add]; congr 2; ring
theorem split_bound {ξ s v w u x e Φ dA df q M C k : ℝ} (hM : 1 ≤ M) (hC : 0 ≤ C) (hk : 0 < k)
    (hs : |s| ≤ M) (hv : |v| ≤ M) (hw : |w| ≤ M) (hu : |u| ≤ M) (hx : |x| ≤ M) (he : |e| ≤ M)
    (ha : |dA| ≤ M*|q|) (hf : |df| ≤ M*|q|) (hq : |q| ≤ C*Real.exp (-k*|ξ|)) (hΦ : |Φ| ≤ C*Real.exp (-k*|ξ|)) :
    |splitSource ξ s v w u x e Φ dA df| ≤ (M*M+3*M + M*M+M)*C*(1+2/k)*Real.exp (-(k/2)*|ξ|) := by
  have hm : 0 ≤ M := by linarith
  let n := 1+|ξ|
  have hn : 1 ≤ n := by dsimp [n]; linarith [abs_nonneg ξ]
  have hx' : |ξ| ≤ n := by dsimp [n]; linarith
  have b1 : |ξ*s+v| ≤ M*n := calc
    _ ≤ |ξ*s|+|v| := abs_add_le ..
    _ ≤ |ξ| * M+M := by rw [abs_mul]; gcongr
    _ = _ := by dsimp [n]; ring
  have b2 : |u*(ξ*s+v)+x*ξ+e-w| ≤ (M*M+3*M)*n := calc
    _ ≤ |u*(ξ*s+v)+x*ξ+e|+|w| := abs_sub ..
    _ ≤ ((|u*(ξ*s+v)|+|x*ξ|)+|e|)+|w| := by linarith only [abs_add_le (u*(ξ*s+v)+x*ξ) e,abs_add_le (u*(ξ*s+v)) (x*ξ)]
    _ ≤ (M*(M*n)+M*n)+M+M := by simp only [abs_mul]; gcongr
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hn hm]
  let z := C*Real.exp (-k*|ξ|)
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have out : |splitSource ξ s v w u x e Φ dA df| ≤ (M*M+3*M + M*M+M)*C*(n*Real.exp (-k*|ξ|)) := calc
    _ ≤ (|(u*(ξ*s+v)+x*ξ+e-w)*Φ| + |dA*s|) + |df| := by
      unfold splitSource; linarith only [abs_add_le ((u*(ξ*s+v)+x*ξ+e-w)*Φ+dA*s) df,abs_add_le ((u*(ξ*s+v)+x*ξ+e-w)*Φ) (dA*s)]
    _ ≤ ((M*M+3*M)*n*z + (M*z)*M)+M*z := by
      simp only [abs_mul]; gcongr
      · exact ha.trans (mul_le_mul_of_nonneg_left hq hm)
      · exact hf.trans (mul_le_mul_of_nonneg_left hq hm)
    _ ≤ _ := by
      rw [mul_assoc (M*M+3*M + M*M+M),← mul_assoc C, mul_comm C n,mul_assoc n]
      nlinarith only [mul_le_mul_of_nonneg_right hn (show 0 ≤ (M*M+M)*z by positivity)]
  exact out.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (absorb_linear hk ξ) (show 0 ≤ (M*M+3*M + M*M+M)*C by positivity))
end DiplomPhysical.Pullback.WeightedSource
namespace DiplomPhysical.Pullback.WeightedSource
open Set FirstJet RegularData SideJets InterfaceJets LayerSourceJet
theorem side_source_bound {A f : Coeff} {l r E T : ℝ} {D : Set (ℝ × ℝ)} {S : ℝ → Set ℝ} {x₀ : ℝ → ℝ}
    (hl : l < r) (hE : 0 < E) (hT : 0 < T) (hx : Continuous x₀) (px : Function.Periodic x₀ T)
    (hu : UniqueDiffOn ℝ D) (hs : ∀ t, x₀ t ∈ S t) (us : ∀ t, UniqueDiffWithinAt ℝ (S t) (x₀ t)) (hm : ∀ t z, z ∈ S t → (z,t) ∈ D)
    (hd : ∀ p : ℝ × ℝ, (p.1,p.2+T) ∈ D ↔ p ∈ D) (hA : ContDiffOn ℝ 1 (full A) (box l r E D)) (hf : ContDiffOn ℝ 1 (full f) (box l r E D))
    (pa : PeriodicData A l r E T D) (pf : PeriodicData f l r E T D) {e v w : ℝ → ℝ} {V C k : ℝ}
    (er : ∀ t, e t ∈ Icc l r) (vs : ∀ t, |slope A f (e t) (x₀ t) t| ≤ V) (vc : ∀ t, |v t| ≤ V) (vw : ∀ t, |w t| ≤ V)
    (hC : 0 ≤ C) (hk : 0 < k) : ∃ B > 0, ∀ t ξ q Φ, e t+q ∈ Icc l r → |q| ≤ C*Real.exp (-k*|ξ|) → |Φ| ≤ C*Real.exp (-k*|ξ|) →
      |sideSource A f (S t) (Icc l r) E (e t) (x₀ t) t ξ (v t) (w t) q Φ| ≤ B*Real.exp (-(k/2)*|ξ|) := by
  obtain ⟨L,hL,bdA⟩ := slice_bounds hl hE hT hx px hu hs us hm hd hA pa
  obtain ⟨F,hF,bdf⟩ := slice_bounds hl hE hT hx px hu hs us hm hd hf pf
  let M := max 1 (max V (max L F))
  have hM : 1 ≤ M := le_max_left ..
  have vM : V ≤ M := (le_max_left ..).trans (le_max_right ..)
  have lM : L ≤ M := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have fM : F ≤ M := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  let B := (M*M+3*M+M*M+M)*C*(1+2/k)
  refine ⟨max 1 B,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro t ξ q Φ hy hq hΦ
  obtain ⟨bu,bx,be,da⟩ := bdA t (e t+q) hy
  have dA := da (e t) (er t)
  have df := (bdf t (e t+q) hy).2.2.2 (e t) (er t)
  simp only [add_sub_cancel_left] at dA df
  exact (split_bound hM hC hk ((vs t).trans vM) ((vc t).trans vM) ((vw t).trans vM) (bu.trans lM) (bx.trans lM) (be.trans lM)
    (dA.trans (mul_le_mul_of_nonneg_right lM (abs_nonneg q))) (df.trans (mul_le_mul_of_nonneg_right fM (abs_nonneg q))) hq hΦ).trans
    (mul_le_mul_of_nonneg_right (le_max_right 1 B) (Real.exp_pos _).le)
end DiplomPhysical.Pullback.WeightedSource
namespace DiplomPhysical.Pullback.WeightedSource
open Set RegularData InterfaceJets LayerSourceJet FirstJet
theorem bounded_phase {v : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hv : Continuous v) (pv : Function.Periodic v T) :
    ∃ B ≥ 0, ∀ t, |v t| ≤ B := by
  obtain ⟨C,hC,H⟩ := phase_bound (l := 0) (r := 0) (F := fun _ t => v t) hT (hv.comp continuous_snd).continuousOn (fun _ _ => pv)
  exact ⟨C,hC,H 0 ⟨le_rfl,le_rfl⟩⟩
theorem trace_slope_bound {A f : Coeff} {e x₀ : ℝ → ℝ} {D : Set (ℝ × ℝ)} {l r E T : ℝ}
    (hE : 0 ≤ E) (hT : 0 < T) (he : Continuous e) (hx : Continuous x₀) (pe : Function.Periodic e T) (px : Function.Periodic x₀ T)
    (hr : ∀ t, e t ∈ Icc l r) (hd : ∀ t, (x₀ t,t) ∈ D) (hn : ∀ t, A (e t) (x₀ t) t 0 ≠ 0)
    (hA : ContinuousOn (full A) (box l r E D)) (hf : ContinuousOn (full f) (box l r E D))
    (pa : PeriodicData A l r E T D) (pf : PeriodicData f l r E T D) :
    ∃ B ≥ 0, ∀ t, |slope A f (e t) (x₀ t) t| ≤ B := by
  let z := fun t : ℝ => ((e t,x₀ t,t),(0:ℝ))
  have cz : Continuous z := ((he.prodMk (hx.prodMk continuous_id)).prodMk continuous_const)
  have hz (t : ℝ) : z t ∈ box l r E D := ⟨⟨hr t,hd t⟩,le_rfl,hE⟩
  apply bounded_phase hT
  · exact ((hf.comp_continuous cz hz).neg).div (hA.comp_continuous cz hz) hn
  · intro t
    change -f (e (t+T)) (x₀ (t+T)) (t+T) 0 / A (e (t+T)) (x₀ (t+T)) (t+T) 0 = _
    rw [pe t,px t]; exact congrArg₂ (fun n d : ℝ => -n/d) (pf (z t) (hz t)) (pa (z t) (hz t))
end DiplomPhysical.Pullback.WeightedSource
namespace DiplomPhysical.Pullback.WeightedSource
open Set RegularData FirstJet LayerSourceJet
theorem interface_budget {A f : Coeff} {l r E T b : ℝ} {D : Set (ℝ × ℝ)} {x₀ e : ℝ → ℝ} {g : ℝ × ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hE : 0 ≤ E) (hT : 0 < T) (hx : ContDiff ℝ 1 x₀) (px : Function.Periodic x₀ T)
    (he : Continuous e) (pe : Function.Periodic e T) (hr : ∀ t, e t ∈ Icc l r) (hd : ∀ t, (x₀ t,t) ∈ D)
    (hn : ∀ t, A (e t) (x₀ t) t 0 ≠ 0) (hA : ContinuousOn (full A) (box l r E D)) (hf : ContinuousOn (full f) (box l r E D))
    (pa : PeriodicData A l r E T D) (pf : PeriodicData f l r E T D) (corr : Solves A f (box l r E D) D g b T x₀ u) :
    ∃ V ≥ 0, ∀ t, |slope A f (e t) (x₀ t) t| ≤ V ∧ |u (x₀ t) t| ≤ V ∧ |deriv x₀ t| ≤ V := by
  obtain ⟨S,hS,bs⟩ := trace_slope_bound hE hT he hx.continuous pe px hr hd hn hA hf pa pf
  obtain ⟨C,hC,bc⟩ := corr.2.2.1
  obtain ⟨X,hX,bx⟩ := bounded_phase hT hx.continuous_deriv_one (LayerForcing.period_deriv px)
  exact ⟨S+C+X,by positivity,fun t => ⟨by linarith [bs t],by linarith [bc t],by linarith [bx t]⟩⟩
end DiplomPhysical.Pullback.WeightedSource
namespace DiplomPhysical.Pullback.WeightedSource
open scoped ContDiff
open Set FirstJet SecondCoefficients JointCTwo RegularData SideJets LayerSourceJet
theorem left_source_envelope {P : EquationData} {φm φp : ℝ → ℝ → ℝ} {E : ℝ} (h : ReducedOnSides P φm φp)
    (hE : 0 < E) (hx : ContDiff ℝ 2 P.x0) (hb : ContDiff ℝ 2 P.um)
    (hA : ContDiffOn ℝ 2 (full P.Am) (box P.stateLo P.stateHi E (leftClosed P.x0)))
    (hf : ContDiffOn ℝ 2 (full P.fm) (box P.stateLo P.stateHi E (leftClosed P.x0)))
    (pA : PeriodicData P.Am P.stateLo P.stateHi E P.T (leftClosed P.x0)) (pf : PeriodicData P.fm P.stateLo P.stateHi E P.T (leftClosed P.x0)) {C k : ℝ} (hC : 0 ≤ C) (hk : 0 < k) :
    let D := leftClosed P.x0
    let Y := Icc P.stateLo P.stateHi
    let u := correction P.Am P.fm (box P.stateLo P.stateHi E D) D (Function.uncurry φm) (-1) P.x0
    ∃ B > 0, ∀ t ξ q Φ, φm (P.x0 t) t+q ∈ Y → |q| ≤ C*Real.exp (-k*|ξ|) → |Φ| ≤ C*Real.exp (-k*|ξ|) →
      |sideSource P.Am P.fm (Icc (-1) (P.x0 t)) Y E (φm (P.x0 t) t) (P.x0 t) t ξ (u (P.x0 t) t) (deriv P.x0 t) q Φ| ≤ B*Real.exp (-(k/2)*|ξ|) := by
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have hd (t : ℝ) : (P.x0 t,t) ∈ leftClosed P.x0 := ⟨(h.geometry.interface_inside t).1.le,le_rfl⟩
  have hg := left_physical_c2 h hx (sliceC2_of_data hE.le hA) (sliceC2_of_data hE.le hf) hb
  have he : Continuous (fun t => φm (P.x0 t) t) := hg.continuousOn.comp_continuous (hx.continuous.prodMk continuous_id) hd
  have ep : Function.Periodic (fun t => φm (P.x0 t) t) P.T := fun t => by simpa only [h.geometry.interface_periodic] using h.periodic_m (P.x0 t,t) (hd t)
  obtain ⟨V,_,H⟩ := interface_budget hE.le h.geometry.period_pos (hx.of_le h12) h.geometry.interface_periodic he ep
    (fun t => h.range_m _ (hd t)) hd (fun t => (h.sign_m _ (hd t)).ne') hA.continuousOn hf.continuousOn pA pf (left_correction h hE hx hb hA hf pA pf)
  exact side_source_bound (state_interval_nondegenerate h) hE h.geometry.period_pos hx.continuous h.geometry.interface_periodic
    (uniqueDiff_left h.geometry (hx.of_le h12)) (S := fun t => Icc (-1) (P.x0 t)) (fun t => hd t)
    (fun t => uniqueDiffOn_Icc (h.geometry.interface_inside t).1 _ (hd t)) (fun _ _ hz => hz)
    (fun p => by simp only [leftClosed,mem_ofPred_eq,h.geometry.interface_periodic]) (hA.of_le h12) (hf.of_le h12) pA pf (fun t => h.range_m _ (hd t))
    (fun t => (H t).1) (fun t => (H t).2.1) (fun t => (H t).2.2) hC hk
theorem right_source_envelope {P : EquationData} {φm φp : ℝ → ℝ → ℝ} {E : ℝ} (h : ReducedOnSides P φm φp)
    (hE : 0 < E) (hx : ContDiff ℝ 2 P.x0) (hb : ContDiff ℝ 2 P.up)
    (hA : ContDiffOn ℝ 2 (full P.Ap) (box P.stateLo P.stateHi E (rightClosed P.x0)))
    (hf : ContDiffOn ℝ 2 (full P.fp) (box P.stateLo P.stateHi E (rightClosed P.x0)))
    (pA : PeriodicData P.Ap P.stateLo P.stateHi E P.T (rightClosed P.x0)) (pf : PeriodicData P.fp P.stateLo P.stateHi E P.T (rightClosed P.x0)) {C k : ℝ} (hC : 0 ≤ C) (hk : 0 < k) :
    let D := rightClosed P.x0
    let Y := Icc P.stateLo P.stateHi
    let u := correction P.Ap P.fp (box P.stateLo P.stateHi E D) D (Function.uncurry φp) 1 P.x0
    ∃ B > 0, ∀ t ξ q Φ, φp (P.x0 t) t+q ∈ Y → |q| ≤ C*Real.exp (-k*|ξ|) → |Φ| ≤ C*Real.exp (-k*|ξ|) →
      |sideSource P.Ap P.fp (Icc (P.x0 t) 1) Y E (φp (P.x0 t) t) (P.x0 t) t ξ (u (P.x0 t) t) (deriv P.x0 t) q Φ| ≤ B*Real.exp (-(k/2)*|ξ|) := by
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have hd (t : ℝ) : (P.x0 t,t) ∈ rightClosed P.x0 := ⟨le_rfl,(h.geometry.interface_inside t).2.le⟩
  have hg := right_physical_c2 h hx (sliceC2_of_data hE.le hA) (sliceC2_of_data hE.le hf) hb
  have he : Continuous (fun t => φp (P.x0 t) t) := hg.continuousOn.comp_continuous (hx.continuous.prodMk continuous_id) hd
  have ep : Function.Periodic (fun t => φp (P.x0 t) t) P.T := fun t => by simpa only [h.geometry.interface_periodic] using h.periodic_p (P.x0 t,t) (hd t)
  obtain ⟨V,_,H⟩ := interface_budget hE.le h.geometry.period_pos (hx.of_le h12) h.geometry.interface_periodic he ep
    (fun t => h.range_p _ (hd t)) hd (fun t => (h.sign_p _ (hd t)).ne) hA.continuousOn hf.continuousOn pA pf (right_correction h hE hx hb hA hf pA pf)
  exact side_source_bound (state_interval_nondegenerate h) hE h.geometry.period_pos hx.continuous h.geometry.interface_periodic
    (uniqueDiff_right h.geometry (hx.of_le h12)) (S := fun t => Icc (P.x0 t) 1) (fun t => hd t)
    (fun t => uniqueDiffOn_Icc (h.geometry.interface_inside t).2 _ (hd t)) (fun _ _ hz => hz)
    (fun p => by simp only [rightClosed,mem_ofPred_eq,h.geometry.interface_periodic]) (hA.of_le h12) (hf.of_le h12) pA pf (fun t => h.range_p _ (hd t))
    (fun t => (H t).1) (fun t => (H t).2.1) (fun t => (H t).2.2) hC hk
end DiplomPhysical.Pullback.WeightedSource
namespace DiplomPhysical.Pullback.WeightedSource
open scoped ContDiff
open Set FirstJet ThirdCoefficients PhysicalRoot HalfDecay FirstLayerSource RegularData LayerSourceJet DiplomEngine.FirstOrderGeneral.Phase
noncomputable def profileSource (A f : Coeff) (l r E b : ℝ) (D : Set (ℝ × ℝ)) (S : ℝ → Set ℝ) (x₀ : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (Q : ℝ → ℝ) (ξ t : ℝ) :=
  sideSource A f (S t) (Icc l r) E (φ (x₀ t) t) (x₀ t) t ξ
    (correction A f (box l r E D) D (Function.uncurry φ) b x₀ (x₀ t) t) (deriv x₀ t) (Q ξ) (deriv Q ξ)
theorem physical_source_decay {P : EquationData} {φm φp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ} (h : ReducedOnSides P φm φp)
    (hE : 0 < E) (hx : ContDiff ℝ 3 P.x0) (hum : ContDiff ℝ 3 P.um) (hup : ContDiff ℝ 3 P.up)
    (hAm : ContDiffOn ℝ 2 (full P.Am) (box P.stateLo P.stateHi E (leftClosed P.x0)))
    (sAm : SliceC3 P.Am P.stateLo P.stateHi (leftClosed P.x0))
    (pAm : PeriodicData P.Am P.stateLo P.stateHi E P.T (leftClosed P.x0))
    (hfm : ContDiffOn ℝ 2 (full P.fm) (box P.stateLo P.stateHi E (leftClosed P.x0)))
    (sfm : SliceC3 P.fm P.stateLo P.stateHi (leftClosed P.x0))
    (pfm : PeriodicData P.fm P.stateLo P.stateHi E P.T (leftClosed P.x0))
    (hAp : ContDiffOn ℝ 2 (full P.Ap) (box P.stateLo P.stateHi E (rightClosed P.x0)))
    (sAp : SliceC3 P.Ap P.stateLo P.stateHi (rightClosed P.x0))
    (pAp : PeriodicData P.Ap P.stateLo P.stateHi E P.T (rightClosed P.x0))
    (hfp : ContDiffOn ℝ 2 (full P.fp) (box P.stateLo P.stateHi E (rightClosed P.x0)))
    (sfp : SliceC3 P.fp P.stateLo P.stateHi (rightClosed P.x0))
    (pfp : PeriodicData P.fp P.stateLo P.stateHi E P.T (rightClosed P.x0))
    (tr : Diplom.Transversality P.Am P.Ap P.x0 φm φp P.T p₀) (ph : Diplom.PhaseCondition P.Am P.Ap P.x0 φm φp) :
    ∃ B > 0, ∃ k > 0, ∀ t Qm Qp,
      LeftProfile (fun y => P.Am y (P.x0 t) t 0) (φm (P.x0 t) t) (p₀ t) Qm →
      RightProfile (fun y => P.Ap y (P.x0 t) t 0) (φp (P.x0 t) t) (p₀ t) Qp →
      (∀ ξ ≤ 0, |profileSource P.Am P.fm P.stateLo P.stateHi E (-1) (leftClosed P.x0) (fun s => Icc (-1) (P.x0 s)) P.x0 φm Qm ξ t| ≤ B*Real.exp (-k*|ξ|)) ∧
      (∀ ξ ≥ 0, |profileSource P.Ap P.fp P.stateLo P.stateHi E 1 (rightClosed P.x0) (fun s => Icc (P.x0 s) 1) P.x0 φp Qp ξ t| ≤ B*Real.exp (-k*|ξ|)) := by
  have ml (t : ℝ) : (P.x0 t,t) ∈ leftClosed P.x0 := ⟨(h.geometry.interface_inside t).1.le,le_rfl⟩
  have mr (t : ℝ) : (P.x0 t,t) ∈ rightClosed P.x0 := ⟨le_rfl,(h.geometry.interface_inside t).2.le⟩
  have pm : InterfacePeriodic P P.Am := fun y hy t => pAm ((y,P.x0 t,t),0) ⟨⟨hy,ml t⟩,le_rfl,hE.le⟩
  have pp : InterfacePeriodic P P.Ap := fun y hy t => pAp ((y,P.x0 t,t),0) ⟨⟨hy,mr t⟩,le_rfl,hE.le⟩
  obtain ⟨kq,hkq,bdq⟩ := physical_profile_decay h hx sAm sfm hum sAp sfp hup pm pp tr ph
  obtain ⟨M,hM,kd,hkd,bdd⟩ := physical_mode_bounds h hx sAm sfm hum sAp sfp hup pm pp tr ph
  let k := min kq kd
  let C := max (P.stateHi-P.stateLo) M
  have hk : 0 < k := lt_min hkq hkd
  have hc : 0 ≤ C := hM.le.trans (le_max_right ..)
  have weaken {a c ξ : ℝ} (ha : k ≤ a) (hc' : c ≤ C) : c*Real.exp (-a*|ξ|) ≤ C*Real.exp (-k*|ξ|) :=
    mul_le_mul hc' (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ha) (abs_nonneg _))) (Real.exp_pos _).le hc
  have h23 : (2 : ℕ∞ω) ≤ 3 := by norm_num
  obtain ⟨Bm,hm,lm⟩ := left_source_envelope h hE (hx.of_le h23) (hum.of_le h23) hAm hfm pAm pfm hc hk
  obtain ⟨Bp,hp,lp⟩ := right_source_envelope h hE (hx.of_le h23) (hup.of_le h23) hAp hfp pAp pfp hc hk
  refine ⟨max Bm Bp,hm.trans_le (le_max_left ..),k/2,by positivity,?_⟩
  intro t Qm Qp L R
  obtain ⟨qm,qp⟩ := bdq t Qm Qp L R
  obtain ⟨dm,dp⟩ := bdd t Qm Qp L R
  have em := h.range_m _ (ml t)
  have ep := h.range_p _ (mr t)
  have hi := tr.in_interval t
  constructor
  · intro ξ hξ
    obtain ⟨lo,up⟩ := L.amplitude ξ hξ
    have hy : φm (P.x0 t) t+Qm ξ ∈ Icc P.stateLo P.stateHi := ⟨by linarith [em.1],by linarith [ep.2,hi.2]⟩
    have hq : |Qm ξ| ≤ C*Real.exp (-k*|ξ|) := (show |Qm ξ| ≤ (P.stateHi-P.stateLo)*Real.exp (-kq*|ξ|) by simpa only [abs_of_nonpos hξ,neg_mul_neg] using qm ξ hξ).trans (weaken (min_le_left ..) (le_max_left ..))
    have hv := dm ξ hξ
    have hd : |deriv Qm ξ| ≤ C*Real.exp (-k*|ξ|) := by rw [abs_of_pos hv.1]; exact hv.2.trans (weaken (min_le_right ..) (le_max_right ..))
    exact (lm t ξ _ _ hy hq hd).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.exp_pos _).le)
  · intro ξ hξ
    obtain ⟨lo,up⟩ := R.amplitude ξ hξ
    have hy : φp (P.x0 t) t+Qp ξ ∈ Icc P.stateLo P.stateHi := ⟨by linarith [em.1,hi.1],by linarith [ep.2]⟩
    have hq : |Qp ξ| ≤ C*Real.exp (-k*|ξ|) := (show |Qp ξ| ≤ (P.stateHi-P.stateLo)*Real.exp (-kq*|ξ|) by simpa only [abs_of_nonneg hξ] using qp ξ hξ).trans (weaken (min_le_left ..) (le_max_left ..))
    have hv := dp ξ hξ
    have hd : |deriv Qp ξ| ≤ C*Real.exp (-k*|ξ|) := by rw [abs_of_pos hv.1]; exact hv.2.trans (weaken (min_le_right ..) (le_max_right ..))
    exact (lp t ξ _ _ hy hq hd).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.exp_pos _).le)
end DiplomPhysical.Pullback.WeightedSource
namespace DiplomPhysical.Pullback.HalfLineResponse
open Set Filter MeasureTheory
open scoped Topology intervalIntegral
theorem tail_bound {H : ℝ → ℝ} {B k : ℝ} (hk : 0 < k)
    (h : ∀ y ≥ 0, |H y| ≤ B*Real.exp (-k*y)) {x : ℝ} (hx : 0 ≤ x) : |tailFlux H x| ≤ B/k*Real.exp (-k*x) := by
  have he := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hk) x).const_mul B
  have hh : ∀ᵐ y ∂volume.restrict (Ioi x), ‖H y‖ ≤ B*Real.exp (-k*y) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
    exact h y (hx.trans hy.le)
  have bd := norm_integral_le_of_norm_le he hh
  unfold tailFlux; rw [abs_neg]; rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr hk)] at bd
  simpa only [Real.norm_eq_abs,neg_div_neg_eq,mul_div_assoc,div_mul_eq_mul_div] using bd
end DiplomPhysical.Pullback.HalfLineResponse
namespace DiplomPhysical.Pullback.HalfLineResponse
open Set Filter MeasureTheory
open scoped Topology intervalIntegral
def halfStrip : Set (ℝ × ℝ) := Ici 0 ×ˢ univ
theorem half_primitive {H : ℝ → ℝ → ℝ} (hc : ContinuousOn (Function.uncurry H) halfStrip) :
    ContinuousOn (fun p : ℝ × ℝ => ∫ s in (0:ℝ)..p.1, H s p.2) halfStrip := by
  let f := fun t s : ℝ => H (max 0 s) t
  have cf : Continuous (Function.uncurry f) := hc.comp_continuous ((continuous_const.max continuous_snd).prodMk continuous_fst) (fun p => ⟨le_max_left 0 p.2,trivial⟩)
  have hi := intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume) (a₀ := 0) cf
  apply (hi.comp (continuous_snd.prodMk continuous_fst)).continuousOn.congr
  intro p hp; apply intervalIntegral.integral_congr; intro z hz
  rw [uIcc_of_le hp.1] at hz; simp [max_eq_right hz.1]
theorem family_flux {H : ℝ → ℝ → ℝ} {T B k : ℝ} (hc : ContinuousOn (Function.uncurry H) halfStrip) (hk : 0 < k)
    (h : ∀ t y, 0 ≤ y → |H y t| ≤ B*Real.exp (-k*y)) (hp : ∀ y ≥ 0, Function.Periodic (H y) T) :
    let G := fun x t => tailFlux (fun y => H y t) x
    ContinuousOn (Function.uncurry G) halfStrip ∧ (∀ x ≥ 0, Function.Periodic (G x) T) ∧
    ∀ t x, 0 ≤ x → HasDerivWithinAt (fun y => G y t) (H x t) (Ici 0) x ∧ |G x t| ≤ B/k*Real.exp (-k*x) := by
  have cs (t : ℝ) : ContinuousOn (fun y => H y t) (Ici 0) := hc.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hy => ⟨hy,trivial⟩)
  have ct (y : ℝ) (hy : 0 ≤ y) : Continuous (H y) := hc.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hy,trivial⟩)
  have c0 : Continuous (fun t => tailFlux (fun y => H y t) 0) := by
    apply Continuous.neg
    apply continuous_of_dominated (μ := volume.restrict (Ioi 0)) (bound := fun y => B*Real.exp (-k*y))
    · exact fun t => (tail_integrable (cs t) hk (h t) le_rfl).aestronglyMeasurable
    · intro t; filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy; exact h t y hy.le
    · exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hk) 0).const_mul B
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy; exact ct y hy.le
  refine ⟨?_,?_,fun t x hx => ⟨tail_derivative (cs t) hk (h t) hx,tail_bound hk (h t) hx⟩⟩
  · apply ((half_primitive hc).add (c0.comp continuous_snd).continuousOn).congr
    intro p hp; have hi := intervalIntegral.integral_interval_add_Ioi (tail_integrable (cs p.2) hk (h p.2) (le_refl 0)) (tail_integrable (cs p.2) hk (h p.2) hp.1)
    change -(∫ y in Ioi p.1, H y p.2) = (∫ y in (0:ℝ)..p.1, H y p.2) + (-(∫ y in Ioi (0:ℝ), H y p.2))
    linarith only [hi]
  · intro x hx t
    change -(∫ y in Ioi x, H y (t+T)) = -(∫ y in Ioi x, H y t)
    apply congrArg Neg.neg
    exact setIntegral_congr_fun measurableSet_Ioi (fun y hy => hp y (hx.trans hy.le) t)
end DiplomPhysical.Pullback.HalfLineResponse

namespace DiplomPhysical.Pullback.HalfLineResponse
open Set MeasureTheory
open scoped Topology intervalIntegral
theorem anti_periodic {f : ℝ → ℝ → ℝ} {T : ℝ} (hf : ∀ s ≥ 0, Function.Periodic (f s) T) {x : ℝ} (hx : 0 ≤ x) :
    Function.Periodic (fun t => anti (fun s => f s t) x) T := by
  intro t
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hx] at hs
  exact hf s hs.1 t
theorem family_response {b g : ℝ → ℝ → ℝ} {d : ℝ → ℝ} {T : ℝ}
    (hb : ContinuousOn (Function.uncurry b) halfStrip) (hg : ContinuousOn (Function.uncurry g) halfStrip) (hd : Continuous d)
    (pb : ∀ x ≥ 0, Function.Periodic (b x) T) (pg : ∀ x ≥ 0, Function.Periodic (g x) T) (pd : Function.Periodic d T) :
    let Y := fun x t => response (fun s => b s t) (fun s => g s t) (d t) x
    ContinuousOn (Function.uncurry Y) halfStrip ∧ (∀ x ≥ 0, Function.Periodic (Y x) T) ∧ (∀ t, Y 0 t = d t) ∧
    ∀ t x, 0 ≤ x → HasDerivWithinAt (fun s => Y s t) (b x t * Y x t + g x t) (Ici 0) x := by
  let J := fun x t => anti (fun s => b s t) x
  let Z := fun s t => Real.exp (-J s t) * g s t
  have cj : ContinuousOn (Function.uncurry J) halfStrip := half_primitive hb
  have cz : ContinuousOn (Function.uncurry Z) halfStrip := (Real.continuous_exp.comp_continuousOn cj.neg).mul hg
  have pj (x : ℝ) (hx : 0 ≤ x) : Function.Periodic (J x) T := anti_periodic pb hx
  have pz (x : ℝ) (hx : 0 ≤ x) : Function.Periodic (Z x) T := fun t => by simp only [Z,pj x hx t,pg x hx t]
  have slice {F : ℝ → ℝ → ℝ} (hf : ContinuousOn (Function.uncurry F) halfStrip) (t : ℝ) : ContinuousOn (fun s => F s t) (Ici 0) :=
    hf.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hs => ⟨hs,trivial⟩)
  refine ⟨(Real.continuous_exp.comp_continuousOn cj).mul ((hd.comp continuous_snd).continuousOn.add (half_primitive cz)),?_,fun _ => response_initial ..,fun t x hx => response_deriv (slice hb t) (slice hg t) _ hx⟩
  intro x hx t
  change Real.exp (J x (t+T))*(d (t+T)+anti (fun s => Z s (t+T)) x) = _
  have hI : anti (fun s => Z s (t+T)) x = anti (fun s => Z s t) x := anti_periodic pz hx t
  rw [pj x hx t,pd t,hI]; rfl
end DiplomPhysical.Pullback.HalfLineResponse
namespace DiplomPhysical.Pullback.HalfLineResponse
open Set MeasureTheory
open scoped Topology intervalIntegral
noncomputable def kernel (b : ℝ → ℝ) (s x : ℝ) := Real.exp (∫ z in s..x, b z)
theorem kernel_bound {b : ℝ → ℝ} {A μ R s x : ℝ} (hb : ContinuousOn b (Ici 0))
    (hA : 0 ≤ A) (hm : 0 ≤ μ) (hR : 0 ≤ R) (cap : ∀ z ≥ 0, b z ≤ A) (tail : ∀ z ≥ R, b z ≤ -μ)
    (hs : 0 ≤ s) (hx : s ≤ x) : kernel b s x ≤ Real.exp ((A+μ)*R) * Real.exp (-μ*(x-s)) := by
  have intg {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) : IntervalIntegrable b volume u v :=
    (hb.mono (show uIcc u v ⊆ Ici 0 by rw [uIcc_of_le hv]; exact fun _ hz => hu.trans hz.1)).intervalIntegrable
  have up {u v c : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) (h : ∀ z ∈ Icc u v, b z ≤ c) : (∫ z in u..v, b z) ≤ c*(v-u) := by
    have H := intervalIntegral.integral_mono_on hv (intg hu hv) (intervalIntegrable_const (c := c)) h
    simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_comm c] using H
  unfold kernel; rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
  by_cases hr : x ≤ R
  · have h := up hs hx (fun z hz => cap z (hs.trans hz.1))
    nlinarith only [h,mul_nonneg (add_nonneg hA hm) (show 0 ≤ R-(x-s) by linarith)]
  by_cases hsr : R ≤ s
  · have h := up hs hx (fun z hz => tail z (hsr.trans hz.1))
    nlinarith only [h,mul_nonneg (add_nonneg hA hm) hR]
  have h1 := le_of_not_ge hsr
  have h2 := le_of_not_ge hr
  rw [← intervalIntegral.integral_add_adjacent_intervals (intg hs h1) (intg hR h2)]
  have hc := up hs h1 (fun z hz => cap z (hs.trans hz.1))
  have ht := up hR h2 (fun z hz => tail z hz.1)
  nlinarith only [hc,ht,mul_nonneg (add_nonneg hA hm) hs]
end DiplomPhysical.Pullback.HalfLineResponse
namespace DiplomPhysical.Pullback.HalfLineResponse
open Set MeasureTheory
open scoped Topology intervalIntegral
theorem convolution_bound {x μ k l : ℝ} (hx : 0 ≤ x) (hm : l < μ) (hk : l ≤ k) :
    (∫ s in (0:ℝ)..x, Real.exp (-μ*(x-s)) * Real.exp (-k*s)) ≤ Real.exp (-l*x)/(μ-l) := by
  let a := μ-l
  have ha : 0 < a := sub_pos.mpr hm
  have mono := intervalIntegral.integral_mono_on (μ := volume) hx (f := fun s => Real.exp (-μ*(x-s))*Real.exp (-k*s)) (g := fun s => Real.exp (-l*x)*Real.exp (-a*(x-s))) (Continuous.intervalIntegrable (by fun_prop) ..) (Continuous.intervalIntegrable (by fun_prop) ..) (fun s hs => by
    rw [← Real.exp_add,← Real.exp_add]; apply Real.exp_le_exp.mpr; dsimp [a]; nlinarith only [mul_le_mul_of_nonneg_right hk hs.1])
  have split := intervalIntegral.integral_Ioi_sub_Ioi (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0) hx
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr ha),integral_exp_mul_Ioi (neg_lt_zero.mpr ha)] at split
  have mass : (∫ s in (0:ℝ)..x, Real.exp (-a*(x-s))) ≤ 1/a := by
    rw [intervalIntegral.integral_comp_sub_left (fun s => Real.exp (-a*s)) x,sub_self,sub_zero,← split]
    simp only [mul_zero,Real.exp_zero,neg_div_neg_eq]; linarith [div_nonneg (Real.exp_pos (-a*x)).le ha.le]
  rw [intervalIntegral.integral_const_mul] at mono
  exact mono.trans (by simpa only [a,mul_one_div] using mul_le_mul_of_nonneg_left mass (Real.exp_pos _).le)
theorem response_duhamel {b : ℝ → ℝ} (hb : ContinuousOn b (Ici 0)) (g : ℝ → ℝ) (d : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    response b g d x = d*kernel b 0 x + ∫ s in (0:ℝ)..x, kernel b s x * g s := by
  unfold response; rw [mul_add]; congr 1
  · unfold kernel anti; ring
  · unfold anti; rw [← intervalIntegral.integral_const_mul]; apply intervalIntegral.integral_congr; intro s hs
    rw [uIcc_of_le hx] at hs
    have ig {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) : IntervalIntegrable b volume u v := (hb.mono (show uIcc u v ⊆ Ici 0 by rw [uIcc_of_le hv]; exact fun _ hz => hu.trans hz.1)).intervalIntegrable
    have h := intervalIntegral.integral_add_adjacent_intervals (ig le_rfl hs.1) (ig hs.1 hs.2)
    dsimp only
    rw [← mul_assoc,← Real.exp_add]; unfold kernel; congr 2; linarith only [h]
end DiplomPhysical.Pullback.HalfLineResponse
namespace DiplomPhysical.Pullback.HalfLineResponse
open Set MeasureTheory
open scoped Topology intervalIntegral
theorem response_bound {b g : ℝ → ℝ} {A D G μ R k l d x : ℝ} (hb : ContinuousOn b (Ici 0))
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hG : 0 ≤ G) (hm : 0 < μ) (hR : 0 ≤ R) (hlm : l < μ) (hlk : l ≤ k)
    (cap : ∀ z ≥ 0, |b z| ≤ A) (tail : ∀ z ≥ R, b z ≤ -μ) (force : ∀ z ≥ 0, |g z| ≤ G*Real.exp (-k*z)) (hd : |d| ≤ D) (hx : 0 ≤ x) :
    |response b g d x| ≤ Real.exp ((A+μ)*R)*(D+G/(μ-l))*Real.exp (-l*x) := by
  let M := Real.exp ((A+μ)*R)
  have hM : 0 ≤ M := (Real.exp_pos _).le
  have K {s : ℝ} (hs : 0 ≤ s) (hsx : s ≤ x) := kernel_bound hb hA hm.le hR (fun z hz => (le_abs_self _).trans (cap z hz)) tail hs hsx
  have h0 : |d*kernel b 0 x| ≤ M*D*Real.exp (-l*x) := by
    rw [abs_mul,abs_of_pos (show 0 < kernel b 0 x from Real.exp_pos _)]
    have eq0 := K (s := 0) le_rfl hx
    rw [sub_zero] at eq0
    calc
      _ ≤ D*(M*Real.exp (-μ*x)) := mul_le_mul hd eq0 (Real.exp_pos _).le hD
      _ ≤ D*(M*Real.exp (-l*x)) := by gcongr
      _ = _ := by ring
  let w := fun s : ℝ => Real.exp (-μ*(x-s))*Real.exp (-k*s)
  have hw : Continuous (fun s => M*G*w s) := by dsimp [w]; fun_prop
  have hi := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := fun s => kernel b s x*g s) hx (g := fun s => M*G*w s) (Filter.Eventually.of_forall (fun s hs => by
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < kernel b s x from Real.exp_pos _)]
    calc _ ≤ (M*Real.exp (-μ*(x-s)))*(G*Real.exp (-k*s)) := mul_le_mul (K hs.1.le hs.2) (force s hs.1.le) (abs_nonneg _) (by positivity)
         _ = _ := by dsimp [w]; ring)) (hw.intervalIntegrable ..)
  rw [Real.norm_eq_abs,intervalIntegral.integral_const_mul] at hi
  have hc := hi.trans (mul_le_mul_of_nonneg_left (convolution_bound hx hlm hlk) (mul_nonneg hM hG))
  rw [response_duhamel hb g d hx]
  exact (abs_add_le ..).trans ((add_le_add h0 hc).trans_eq (by dsimp only [M]; ring))
end DiplomPhysical.Pullback.HalfLineResponse
namespace DiplomPhysical.Pullback.HalfLineResponse
open Set MeasureTheory
open scoped Topology intervalIntegral
noncomputable def outwardY (b H : ℝ → ℝ → ℝ) (d : ℝ → ℝ) (x t : ℝ) :=
  response (fun z => b z t) (tailFlux (fun z => H z t)) (d t) x
noncomputable def outwardV (b H : ℝ → ℝ → ℝ) (d : ℝ → ℝ) (x t : ℝ) :=
  b x t * outwardY b H d x t + tailFlux (fun z => H z t) x
theorem outward_jet {b H bx : ℝ → ℝ → ℝ} {d : ℝ → ℝ} {T B k : ℝ}
    (cb : ContinuousOn (Function.uncurry b) halfStrip) (ch : ContinuousOn (Function.uncurry H) halfStrip) (cd : Continuous d)
    (pb : ∀ x ≥ 0, Function.Periodic (b x) T) (ph : ∀ x ≥ 0, Function.Periodic (H x) T) (pd : Function.Periodic d T)
    (db : ∀ t x, 0 ≤ x → HasDerivWithinAt (fun z => b z t) (bx x t) (Ici 0) x) (hk : 0 < k) (bd : ∀ t x, 0 ≤ x → |H x t| ≤ B*Real.exp (-k*x)) :
    let Y := outwardY b H d
    let V := outwardV b H d
    ContinuousOn (Function.uncurry Y) halfStrip ∧ ContinuousOn (Function.uncurry V) halfStrip ∧
    (∀ x ≥ 0, Function.Periodic (Y x) T ∧ Function.Periodic (V x) T) ∧
    (∀ t, Y 0 t = d t ∧ V 0 t = b 0 t*d t - ∫ z in Ioi (0:ℝ), H z t) ∧
    ∀ t x, 0 ≤ x → HasDerivWithinAt (fun z => Y z t) (V x t) (Ici 0) x ∧
      HasDerivWithinAt (fun z => V z t) (bx x t*Y x t + b x t*V x t + H x t) (Ici 0) x := by
  obtain ⟨cg,pg,dg⟩ := family_flux ch hk bd ph
  obtain ⟨cy,py,y0,dy⟩ := family_response cb cg cd pb pg pd
  refine ⟨cy,(cb.mul cy).add cg,fun x hx => ⟨py x hx,?_⟩,fun t => ⟨y0 t,?_⟩,fun t x hx => ⟨dy t x hx,?_⟩⟩
  · intro t; unfold outwardV; rw [pb x hx t,show outwardY b H d x (t+T) = outwardY b H d x t from py x hx t,show tailFlux (fun z => H z (t+T)) x = tailFlux (fun z => H z t) x from pg x hx t]
  · unfold outwardV tailFlux; rw [show outwardY b H d 0 t = d t from y0 t]; rfl
  · convert! ((db t x hx).mul (dy t x hx)).add (dg t x hx).1 using 1
theorem outward_decay {b H : ℝ → ℝ → ℝ} {d : ℝ → ℝ} {A B D R μ k : ℝ}
    (cb : ContinuousOn (Function.uncurry b) halfStrip) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hR : 0 ≤ R) (hm : 0 < μ) (hk : 0 < k)
    (cap : ∀ t x, 0 ≤ x → |b x t| ≤ A) (tail : ∀ t x, R ≤ x → b x t ≤ -μ) (bd : ∀ t x, 0 ≤ x → |H x t| ≤ B*Real.exp (-k*x)) (dd : ∀ t, |d t| ≤ D) :
    let l := min μ k / 2
    let L := Real.exp ((A+μ)*R)*(D+(B/k)/(μ-l))
    ∀ t x, 0 ≤ x → |outwardY b H d x t| + |outwardV b H d x t| ≤ (1+(1+A)*L+B/k)*Real.exp (-l*x) := by
  let l := min μ k / 2
  have hl : l < min μ k := half_lt_self (lt_min hm hk)
  have hlm := hl.trans_le (min_le_left μ k)
  have hlk := (hl.trans_le (min_le_right μ k)).le
  let L := Real.exp ((A+μ)*R)*(D+(B/k)/(μ-l))
  dsimp only
  intro t x hx
  have cs : ContinuousOn (fun z => b z t) (Ici 0) := cb.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hz => ⟨hz,trivial⟩)
  have gbd (z : ℝ) (hz : 0 ≤ z) := tail_bound hk (bd t) hz
  have ybd : |outwardY b H d x t| ≤ L*Real.exp (-l*x) := response_bound cs hA hD (div_nonneg hB hk.le) hm hR hlm hlk (cap t) (tail t) gbd (dd t) hx
  have eqg := (gbd x hx).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hlk) hx)) (div_nonneg hB hk.le))
  have vbd : |outwardV b H d x t| ≤ A*(L*Real.exp (-l*x))+(B/k)*Real.exp (-l*x) := by
    apply (abs_add_le ..).trans; rw [abs_mul]; exact add_le_add (mul_le_mul (cap t x hx) ybd (abs_nonneg _) hA) eqg
  change _ ≤ (1+(1+A)*L+B/k)*Real.exp (-l*x)
  linarith only [ybd,vbd,Real.exp_pos (-l*x)]
end DiplomPhysical.Pullback.HalfLineResponse
namespace DiplomPhysical.Pullback.HalfLineResponse
open Set MeasureTheory
open scoped Topology intervalIntegral
def leftStrip : Set (ℝ × ℝ) := Iic 0 ×ˢ univ
noncomputable def leftY (a H : ℝ → ℝ → ℝ) (d : ℝ → ℝ) (ξ t : ℝ) :=
  outwardY (fun s t => -a (-s) t) (fun s t => H (-s) t) d (-ξ) t
noncomputable def leftV (a H : ℝ → ℝ → ℝ) (d : ℝ → ℝ) (ξ t : ℝ) :=
  -outwardV (fun s t => -a (-s) t) (fun s t => H (-s) t) d (-ξ) t
theorem left_jet {a H ax : ℝ → ℝ → ℝ} {d : ℝ → ℝ} {T B k : ℝ}
    (ca : ContinuousOn (Function.uncurry a) leftStrip) (ch : ContinuousOn (Function.uncurry H) leftStrip) (cd : Continuous d)
    (pa : ∀ ξ ≤ 0, Function.Periodic (a ξ) T) (ph : ∀ ξ ≤ 0, Function.Periodic (H ξ) T) (pd : Function.Periodic d T)
    (da : ∀ t ξ, ξ ≤ 0 → HasDerivWithinAt (fun z => a z t) (ax ξ t) (Iic 0) ξ) (hk : 0 < k)
    (bd : ∀ t ξ, ξ ≤ 0 → |H ξ t| ≤ B*Real.exp (-k*|ξ|)) :
    let Y := leftY a H d
    let V := leftV a H d
    ContinuousOn (Function.uncurry Y) leftStrip ∧ ContinuousOn (Function.uncurry V) leftStrip ∧
    (∀ ξ ≤ 0, Function.Periodic (Y ξ) T ∧ Function.Periodic (V ξ) T) ∧
    (∀ t, Y 0 t = d t ∧ V 0 t = a 0 t*d t + ∫ s in Iic (0:ℝ), H s t) ∧
    ∀ t ξ, ξ ≤ 0 → HasDerivWithinAt (fun z => Y z t) (V ξ t) (Iic 0) ξ ∧
      HasDerivWithinAt (fun z => V z t) (ax ξ t*Y ξ t + a ξ t*V ξ t + H ξ t) (Iic 0) ξ := by
  let b := fun x t => -a (-x) t
  let F := fun x t => H (-x) t
  let u := outwardY b F d
  let v := outwardV b F d
  let m := fun p : ℝ × ℝ => (-p.1,p.2)
  have cm : Continuous m := continuous_fst.neg.prodMk continuous_snd
  have mL : MapsTo m halfStrip leftStrip := by
    intro p hp; change -p.1 ≤ 0 ∧ p.2 ∈ (univ : Set ℝ); exact ⟨neg_nonpos.mpr (show 0 ≤ p.1 from hp.1),trivial⟩
  have mR : MapsTo m leftStrip halfStrip := by
    intro p hp; change 0 ≤ -p.1 ∧ p.2 ∈ (univ : Set ℝ); exact ⟨neg_nonneg.mpr (show p.1 ≤ 0 from hp.1),trivial⟩
  have db (t x : ℝ) (hx : 0 ≤ x) : HasDerivWithinAt (fun z => b z t) (ax (-x) t) (Ici 0) x := by
    have hm : MapsTo (fun z : ℝ => -z) (Ici 0) (Iic 0) := fun z hz => (show -z ≤ 0 from neg_nonpos.mpr (show 0 ≤ z from hz))
    have h := ((da t (-x) (neg_nonpos.mpr hx)).comp x (hasDerivAt_id x).neg.hasDerivWithinAt hm).neg
    simpa [b,Function.comp_def,Pi.neg_def] using h
  obtain ⟨cu,cv,per,anchor,jets⟩ := outward_jet (b := b) (H := F) (ca.comp cm.continuousOn mL).neg (ch.comp cm.continuousOn mL) cd
    (fun x hx t => congrArg Neg.neg (pa _ (neg_nonpos.mpr hx) t)) (fun x hx => ph _ (neg_nonpos.mpr hx)) pd db hk
    (fun t x hx => by simpa [F,abs_of_nonneg hx] using bd t (-x) (neg_nonpos.mpr hx))
  refine ⟨cu.comp cm.continuousOn mR,(cv.comp cm.continuousOn mR).neg,fun ξ hξ => ⟨(per (-ξ) (neg_nonneg.mpr hξ)).1,fun t => congrArg Neg.neg ((per (-ξ) (neg_nonneg.mpr hξ)).2 t)⟩,?_,?_⟩
  · intro t; obtain ⟨y0,v0⟩ := anchor t
    change u (-0) t = d t ∧ -v (-0) t = _
    simp only [neg_zero]; constructor
    · exact y0
    · change v 0 t = b 0 t*d t - ∫ s in Ioi (0:ℝ), F s t at v0
      have ei : (∫ s in Ioi (0:ℝ), H (-s) t) = ∫ s in Iic (0:ℝ), H s t := by simpa only [neg_zero] using integral_comp_neg_Ioi (0:ℝ) (fun z => H z t)
      rw [v0]; simp only [b,F,neg_zero,ei]; ring
  · intro t ξ hξ
    have hm : MapsTo (fun z : ℝ => -z) (Iic 0) (Ici 0) := fun z hz => (show 0 ≤ -z from neg_nonneg.mpr (show z ≤ 0 from hz))
    obtain ⟨du,dv⟩ := jets t (-ξ) (neg_nonneg.mpr hξ)
    have h1 := du.comp ξ (hasDerivAt_id ξ).neg.hasDerivWithinAt hm
    have h2 := (dv.comp ξ (hasDerivAt_id ξ).neg.hasDerivWithinAt hm).neg
    constructor
    · simpa [leftY,leftV,b,F,Function.comp_def] using h1
    · simpa [leftY,leftV,b,F,Function.comp_def,Pi.neg_def] using h2
end DiplomPhysical.Pullback.HalfLineResponse
namespace DiplomPhysical.Pullback.HalfLineResponse
open Set
theorem left_decay {a H : ℝ → ℝ → ℝ} {d : ℝ → ℝ} {A B D R μ k : ℝ}
    (ca : ContinuousOn (Function.uncurry a) leftStrip) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hR : 0 ≤ R) (hm : 0 < μ) (hk : 0 < k)
    (cap : ∀ t ξ, ξ ≤ 0 → |a ξ t| ≤ A) (tail : ∀ t ξ, ξ ≤ -R → μ ≤ a ξ t) (bd : ∀ t ξ, ξ ≤ 0 → |H ξ t| ≤ B*Real.exp (-k*|ξ|)) (dd : ∀ t, |d t| ≤ D) :
    let l := min μ k / 2
    let L := Real.exp ((A+μ)*R)*(D+(B/k)/(μ-l))
    ∀ t ξ, ξ ≤ 0 → |leftY a H d ξ t| + |leftV a H d ξ t| ≤ (1+(1+A)*L+B/k)*Real.exp (-l*|ξ|) := by
  let b := fun x t => -a (-x) t
  let F := fun x t => H (-x) t
  have cb : ContinuousOn (Function.uncurry b) halfStrip := (ca.comp (continuous_fst.neg.prodMk continuous_snd).continuousOn (fun p (hp : p ∈ halfStrip) => (show (-p.1,p.2) ∈ leftStrip from ⟨show -p.1 ≤ 0 from neg_nonpos.mpr (show 0 ≤ p.1 from hp.1),trivial⟩))).neg
  have dec := outward_decay (H := F) cb hA hB hD hR hm hk (fun t x hx => by simpa [b] using cap t (-x) (neg_nonpos.mpr hx))
    (fun t x hx => neg_le_neg (tail t (-x) (neg_le_neg hx))) (fun t x hx => by simpa [F,abs_of_nonneg hx] using bd t (-x) (neg_nonpos.mpr hx)) dd
  dsimp only; intro t ξ hξ
  simpa only [leftY,leftV,abs_neg,abs_of_nonpos hξ,b,F] using dec t (-ξ) (neg_nonneg.mpr hξ)
end DiplomPhysical.Pullback.HalfLineResponse

namespace DiplomPhysical.Pullback.FirstMatch
open Set Filter ParameterDerivativeContract JointVariation
open scoped Topology
theorem positive_segments {Q : ℝ → ℝ → ℝ} (c : ∀ X > 0, ContinuousOn (fun p : ℝ × ℝ => Q (X*p.1) p.2) strip) :
    ContinuousOn (Function.uncurry Q) (Ici 0 ×ˢ univ) := by
  intro p hp
  let X := p.1+1
  have hX : 0 < X := by dsimp [X]; linarith [show 0 ≤ p.1 from hp.1]
  let f := fun z : ℝ × ℝ => (z.1/X,z.2)
  have cf : Continuous f := (continuous_fst.div_const X).prodMk continuous_snd
  have hs : f p ∈ strip := ⟨⟨div_nonneg hp.1 hX.le,(div_le_one hX).2 (by dsimp [X]; linarith)⟩,trivial⟩
  have ev : ∀ᶠ z in 𝓝[Ici (0:ℝ) ×ˢ (univ : Set ℝ)] p, f z ∈ strip := by
    have hlt : p.1 < X := by dsimp [X]; linarith
    filter_upwards [self_mem_nhdsWithin, (continuous_fst.continuousAt.eventually (Iio_mem_nhds hlt)).filter_mono nhdsWithin_le_nhds] with z hz h
    exact ⟨⟨div_nonneg hz.1 hX.le,(div_le_one hX).2 h.le⟩,trivial⟩
  have ht := (c X hX (f p) hs).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨cf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,ev⟩)
  have e (y : ℝ) : X*(y/X) = y := by field_simp
  change Tendsto (fun z : ℝ × ℝ => Q z.1 z.2) _ (𝓝 (Q p.1 p.2))
  simpa only [Function.comp_def,f,e] using ht
theorem negative_segments {Q : ℝ → ℝ → ℝ} (c : ∀ X < 0, ContinuousOn (fun p : ℝ × ℝ => Q (X*p.1) p.2) strip) :
    ContinuousOn (Function.uncurry Q) (Iic 0 ×ˢ univ) := by
  have hr := positive_segments (Q := fun x t => Q (-x) t) (fun X hx => by simpa only [neg_mul] using c (-X) (neg_lt_zero.mpr hx))
  have hm : MapsTo (fun p : ℝ × ℝ => (-p.1,p.2)) (Iic 0 ×ˢ univ) (Ici 0 ×ˢ univ) := fun p hp => ⟨show 0 ≤ -p.1 from neg_nonneg.mpr (show p.1 ≤ 0 from hp.1),trivial⟩
  have H := hr.comp (f := fun p : ℝ × ℝ => (-p.1,p.2)) (continuous_fst.neg.prodMk continuous_snd).continuousOn hm
  change ContinuousOn (fun x : ℝ × ℝ => Q x.1 x.2) _
  simpa [Function.comp_def,Function.uncurry] using H
end DiplomPhysical.Pullback.FirstMatch
namespace DiplomPhysical.Pullback.RegularSideSolver
open Set FiniteInterval JointVariation ParameterDerivativeContract
theorem trace_continuous_of_side_data {a W h : ℝ → ℝ → ℝ} {b T : ℝ} {x₀ : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hT : 0 < T) (hx : Continuous x₀) (xp : Function.Periodic x₀ T) (hL : ∀ t, x₀ t-b ≠ 0)
    (hm : ∀ s ∈ spatialInterval, ∀ t, (coordinate b x₀ s t,t) ∈ D)
    (ca : ContinuousOn (Function.uncurry a) D) (cw : ContinuousOn (Function.uncurry W) D) (ch : ContinuousOn (Function.uncurry h) D)
    (hn : ∀ p ∈ D, a p.1 p.2 ≠ 0)
    (per : ∀ p ∈ D, a p.1 (p.2+T) = a p.1 p.2 ∧ W p.1 (p.2+T) = W p.1 p.2 ∧ h p.1 (p.2+T) = h p.1 p.2) :
    let lift := fun (f : ℝ → ℝ → ℝ) s t => f (coordinate b x₀ s t) t
    let v := physical (lift a) (lift W) (lift h) b x₀
    Continuous (fun t => v (x₀ t) t) := by
  let lift := fun (f : ℝ → ℝ → ℝ) s t => f (coordinate b x₀ s t) t
  let v := physical (lift a) (lift W) (lift h) b x₀
  let z := sol (lift a) (lift W) (lift h) b x₀
  have mapc : Continuous (fun q : ℝ × ℝ => (coordinate b x₀ q.1 q.2,q.2)) := by unfold coordinate; fun_prop
  have cont (f : ℝ → ℝ → ℝ) (hf : ContinuousOn (Function.uncurry f) D) : ContinuousOn (Function.uncurry (lift f)) strip :=
    hf.comp mapc.continuousOn (fun q hq => hm _ hq.1 _)
  have pp (s : ℝ) (hs : s ∈ spatialInterval) : Function.Periodic (lift a s) T ∧ Function.Periodic (lift W s) T ∧ Function.Periodic (lift h s) T := by
    have eqc (t : ℝ) : coordinate b x₀ s (t+T) = coordinate b x₀ s t := by simp only [coordinate,xp t]
    exact ⟨fun t => by simpa only [lift,eqc] using (per _ (hm s hs t)).1,fun t => by simpa only [lift,eqc] using (per _ (hm s hs t)).2.1,fun t => by simpa only [lift,eqc] using (per _ (hm s hs t)).2.2⟩
  obtain ⟨_,cz,_,_,_⟩ := solve_on_strip hT hx xp (cont a ca) (cont W cw) (cont h ch) (fun s hs t => hn _ (hm s hs t)) pp
  have ht (t : ℝ) : v (x₀ t) t = z 1 t := (physical_anchors _ _ _ _ _ _ (hL t)).2
  have one : (1:ℝ) ∈ spatialInterval := ⟨zero_le_one,le_rfl⟩
  have cs : Continuous (fun t => z 1 t) := cz.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨one,trivial⟩)
  exact cs.congr (fun t => (ht t).symm)
end DiplomPhysical.Pullback.RegularSideSolver
namespace DiplomPhysical.Pullback.RegularData
open Set SideJets FirstJet SecondCoefficients JointCTwo ParameterDerivativeContract RegularSideSolver
open scoped ContDiff
theorem correction_trace_continuous {l r E T b : ℝ} {D : Set (ℝ × ℝ)} {A f : Coeff} {g : ℝ × ℝ → ℝ} {x₀ : ℝ → ℝ}
    (hl : l < r) (hE : 0 < E) (hT : 0 < T) (hx : Continuous x₀) (xp : Function.Periodic x₀ T) (hL : ∀ t, x₀ t-b ≠ 0)
    (hm : ∀ s ∈ spatialInterval, ∀ t, (coordinate b x₀ s t,t) ∈ D) (ud : UniqueDiffOn ℝ D)
    (hd : ∀ p : ℝ × ℝ, (p.1,p.2+T) ∈ D ↔ p ∈ D) (hg : ContDiffOn ℝ 2 g D) (pg : ∀ p ∈ D, g (p.1,p.2+T) = g p)
    (hr : MapsTo g D (Icc l r)) (hn : ∀ p ∈ D, weightA A g p ≠ 0)
    (hA : ContDiffOn ℝ 1 (full A) (box l r E D)) (hf : ContDiffOn ℝ 1 (full f) (box l r E D))
    (pA : PeriodicData A l r E T D) (pf : PeriodicData f l r E T D) :
    Continuous (fun t => correction A f (box l r E D) D g b x₀ (x₀ t) t) := by
  obtain ⟨ca,cw,ch⟩ := data_continuous hl hE ud hg hr hA hf
  exact trace_continuous_of_side_data (a := Function.curry (weightA A g)) (W := Function.curry (weightW A f _ D g)) (h := Function.curry (source A f _ D g)) hT hx xp hL hm ca cw ch hn (data_periodic hE.le hd pg hr pA pf)
theorem left_correction_trace_continuous {P : EquationData} {φm φp : ℝ → ℝ → ℝ} {E : ℝ} (h : ReducedOnSides P φm φp)
    (hE : 0 < E) (hx : ContDiff ℝ 2 P.x0) (hb : ContDiff ℝ 2 P.um)
    (hA : ContDiffOn ℝ 2 (full P.Am) (box P.stateLo P.stateHi E (leftClosed P.x0)))
    (hf : ContDiffOn ℝ 2 (full P.fm) (box P.stateLo P.stateHi E (leftClosed P.x0)))
    (pA : PeriodicData P.Am P.stateLo P.stateHi E P.T (leftClosed P.x0)) (pf : PeriodicData P.fm P.stateLo P.stateHi E P.T (leftClosed P.x0)) :
    let D := leftClosed P.x0
    let K := box P.stateLo P.stateHi E D
    let g := Function.uncurry φm
    Continuous (fun t => correction P.Am P.fm K D g (-1) P.x0 (P.x0 t) t) := by
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have hg := left_physical_c2 h hx (sliceC2_of_data hE.le hA) (sliceC2_of_data hE.le hf) hb
  exact correction_trace_continuous (state_interval_nondegenerate h) hE h.geometry.period_pos hx.continuous h.geometry.interface_periodic
    (fun t => (sub_pos.mpr (h.geometry.interface_inside t).1).ne') (fun s hs t => coordinate_left_closed _ s t (h.geometry.interface_inside t).1 hs)
    (uniqueDiff_left h.geometry (hx.of_le h12)) (fun p => by simp only [leftClosed,mem_ofPred_eq,h.geometry.interface_periodic]) hg h.periodic_m
    (fun _ hp => h.range_m _ hp) (fun p hp => (h.sign_m p hp).ne') (hA.of_le h12) (hf.of_le h12) pA pf
theorem right_correction_trace_continuous {P : EquationData} {φm φp : ℝ → ℝ → ℝ} {E : ℝ} (h : ReducedOnSides P φm φp)
    (hE : 0 < E) (hx : ContDiff ℝ 2 P.x0) (hb : ContDiff ℝ 2 P.up)
    (hA : ContDiffOn ℝ 2 (full P.Ap) (box P.stateLo P.stateHi E (rightClosed P.x0)))
    (hf : ContDiffOn ℝ 2 (full P.fp) (box P.stateLo P.stateHi E (rightClosed P.x0)))
    (pA : PeriodicData P.Ap P.stateLo P.stateHi E P.T (rightClosed P.x0)) (pf : PeriodicData P.fp P.stateLo P.stateHi E P.T (rightClosed P.x0)) :
    let D := rightClosed P.x0
    let K := box P.stateLo P.stateHi E D
    let g := Function.uncurry φp
    Continuous (fun t => correction P.Ap P.fp K D g (1) P.x0 (P.x0 t) t) := by
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have hg := right_physical_c2 h hx (sliceC2_of_data hE.le hA) (sliceC2_of_data hE.le hf) hb
  exact correction_trace_continuous (state_interval_nondegenerate h) hE h.geometry.period_pos hx.continuous h.geometry.interface_periodic
    (fun t => (sub_neg.mpr (h.geometry.interface_inside t).2).ne) (fun s hs t => coordinate_right_closed _ s t (h.geometry.interface_inside t).2 hs)
    (uniqueDiff_right h.geometry (hx.of_le h12)) (fun p => by simp only [rightClosed,mem_ofPred_eq,h.geometry.interface_periodic]) hg h.periodic_p
    (fun _ hp => h.range_p _ hp) (fun p hp => (h.sign_p p hp).ne) (hA.of_le h12) (hf.of_le h12) pA pf
end DiplomPhysical.Pullback.RegularData
namespace DiplomPhysical.Pullback.FirstMatch
open Set FirstJet RegularData SideJets InterfaceJets LayerSourceJet FirstLayerSource
open scoped Topology intervalIntegral
structure Field (J : Set ℝ) (T : ℝ) (F : ℝ → ℝ → ℝ) : Prop where
  cont : ContinuousOn (Function.uncurry F) (J ×ˢ univ)
  per : ∀ x ∈ J, Function.Periodic (F x) T
theorem time_field {f : ℝ → ℝ} {J : Set ℝ} {T : ℝ} (c : Continuous f) (p : Function.Periodic f T) : Field J T (fun _ t => f t) := ⟨(c.comp continuous_snd).continuousOn, fun _ _ => p⟩
theorem state_sample {f u : ℝ → ℝ → ℝ} {J Y : Set ℝ} {T : ℝ} (cf : Field Y T f) (cu : Field J T u) (hu : ∀ x ∈ J, ∀ t, u x t ∈ Y) : Field J T (fun x t => f (u x t) t) := by
  refine ⟨cf.cont.comp (cu.cont.prodMk continuous_snd.continuousOn) (fun p hp => ⟨hu _ hp.1 _,trivial⟩),?_⟩
  intro x hx t; change f (u x (t+T)) (t+T) = f (u x t) t; rw [cu.per x hx t,cf.per _ (hu _ hx _) t]
theorem interface_fields {A : Coeff} {l r E T : ℝ} {D : Set (ℝ × ℝ)} {S : ℝ → Set ℝ} {x₀ : ℝ → ℝ}
    (hl : l < r) (hE : 0 < E) (cx : Continuous x₀) (px : Function.Periodic x₀ T) (ud : UniqueDiffOn ℝ D)
    (hd : ∀ p : ℝ × ℝ, (p.1,p.2+T) ∈ D ↔ p ∈ D) (hs : ∀ t, x₀ t ∈ S t) (us : ∀ t, UniqueDiffWithinAt ℝ (S t) (x₀ t)) (hm : ∀ t z, z ∈ S t → (z,t) ∈ D)
    (hA : ContDiffOn ℝ 1 (full A) (box l r E D)) (pa : PeriodicData A l r E T D) :
    Field (Icc l r) T (fun y t => A y (x₀ t) t 0) ∧ Field (Icc l r) T (fun y t => derivWithin (fun z => A z (x₀ t) t 0) (Icc l r) y) ∧
    Field (Icc l r) T (fun y t => derivWithin (fun z => A y z t 0) (S t) (x₀ t)) ∧ Field (Icc l r) T (fun y t => derivWithin (fun z => A y (x₀ t) t z) (Icc 0 E) 0) := by
  let K := box l r E D
  let z := fun p : ℝ × ℝ => ((p.1,x₀ p.2,p.2),(0:ℝ))
  have cz : Continuous z := by dsimp [z]; fun_prop
  have mz : MapsTo z (Icc l r ×ˢ univ) K := fun p hp => ⟨⟨hp.1,hm _ _ (hs _)⟩,le_rfl,hE.le⟩
  have uk : UniqueDiffOn ℝ K := ((uniqueDiffOn_Icc hl).prod ud).prod (uniqueDiffOn_Icc hE)
  have J (v : BoxPoint) : Field (Icc l r) T (fun y t => direction K (full A) v (z (y,t))) := by
    refine ⟨(direction_smooth (n := 0) uk hA v).continuousOn.comp cz.continuousOn mz,?_⟩
    intro y hy t
    let b : BoxPoint := ((0,0,T),0)
    have eb (q : BoxPoint) : q+b = ((q.1.1,q.1.2.1,q.1.2.2+T),q.2) := by ext <;> simp [b]
    have db (q : BoxPoint) : q+b ∈ K ↔ q ∈ K := by rw [eb]; exact and_congr (and_congr_right (fun _ => hd q.1.2)) Iff.rfl
    have ez : z (y,t+T) = z (y,t)+b := by rw [eb]; simp [z,px t]
    change direction K (full A) v (z (y,t+T)) = _; rw [ez]
    exact direction_shift db (fun q hq => eb q ▸ pa q hq) v _ (mz (show (y,t) ∈ _ from ⟨hy,trivial⟩))
  have transfer {f : ℝ → ℝ → ℝ} {v : BoxPoint} (eq : ∀ y ∈ Icc l r, ∀ t, f y t = direction K (full A) v (z (y,t))) : Field (Icc l r) T f := by
    refine ⟨(J v).cont.congr (fun p hp => eq _ hp.1 _),fun y hy t => (eq _ hy _).trans (((J v).per _ hy t).trans (eq _ hy _).symm)⟩
  have ids (y : ℝ) (hy : y ∈ Icc l r) (t : ℝ) := actual_slices hA hl hE hy (hs t) (us t) (hm t)
  refine ⟨⟨hA.continuousOn.comp cz.continuousOn mz,fun y hy t => ?_⟩, transfer (fun y hy t => (ids y hy t).1),transfer (fun y hy t => (ids y hy t).2.1),transfer (fun y hy t => (ids y hy t).2.2)⟩
  rw [px t]; exact pa (z (y,t)) (mz (show (y,t) ∈ _ from ⟨hy,trivial⟩))
end DiplomPhysical.Pullback.FirstMatch
namespace DiplomPhysical.Pullback.FirstMatch
open Set FirstJet RegularData LayerSourceJet FirstLayerSource MatchingIntegral
open scoped intervalIntegral Topology
theorem mode_field {Q A : ℝ → ℝ → ℝ} {e : ℝ → ℝ} {l r T : ℝ} {J : Set ℝ} (hl : l < r)
    (cf : ContDiffOn ℝ 3 (Function.uncurry A) (Icc l r ×ˢ univ)) (pf : ∀ y ∈ Icc l r, Function.Periodic (A y) T)
    (ce : ContDiff ℝ 3 e) (pe : Function.Periodic e T) (er : ∀ t, e t ∈ Icc l r) (cq : Field J T Q)
    (ur : ∀ x ∈ J, ∀ t, e t+Q x t ∈ Icc l r)
    (ode : ∀ x ∈ J, ∀ t, HasDerivAt (fun z => Q z t) (Diplom.FF (fun y => A y t) (e t) (e t+Q x t)) x) :
    Field J T (fun x t => deriv (fun z => Q z t) x) := by
  have cu := (ce.continuous.comp continuous_snd).continuousOn.add cq.cont
  have ci := (moving_integral hl cf ce er).continuousOn.comp (f := fun p : ℝ × ℝ => (p.2,e p.2+Q p.1 p.2)) (continuous_snd.continuousOn.prodMk cu) (fun p (hp : p ∈ J ×ˢ univ) => ⟨trivial,ur _ hp.1 _⟩)
  refine ⟨ci.congr (fun p hp => (ode _ hp.1 _).deriv),?_⟩
  intro x hx t; change deriv (fun z => Q z (t+T)) x = deriv (fun z => Q z t) x
  rw [(ode _ hx _).deriv,(ode _ hx t).deriv,pe t,cq.per x hx t]
  exact intervalIntegral.integral_congr (fun y hy => pf y (uIcc_subset_Icc (er t) (ur _ hx t) hy) t)
theorem source_field {A f : Coeff} {l r E T : ℝ} {x₀ e v speed : ℝ → ℝ} {S : ℝ → Set ℝ} {J : Set ℝ} {Q : ℝ → ℝ → ℝ}
    (Ae : Field (Icc l r) T (fun y t => A y (x₀ t) t 0)) (fe : Field (Icc l r) T (fun y t => f y (x₀ t) t 0))
    (Au : Field (Icc l r) T (fun y t => derivWithin (fun z => A z (x₀ t) t 0) (Icc l r) y))
    (Ax : Field (Icc l r) T (fun y t => derivWithin (fun z => A y z t 0) (S t) (x₀ t)))
    (Az : Field (Icc l r) T (fun y t => derivWithin (fun z => A y (x₀ t) t z) (Icc 0 E) 0))
    (ce : Continuous e) (pe : Function.Periodic e T) (er : ∀ t, e t ∈ Icc l r) (hn : ∀ t, A (e t) (x₀ t) t 0 ≠ 0)
    (cv : Continuous v) (pv : Function.Periodic v T) (cw : Continuous speed) (pw : Function.Periodic speed T)
    (cq : Field J T Q) (cΦ : Field J T (fun x t => deriv (fun z => Q z t) x)) (ur : ∀ x ∈ J, ∀ t, e t+Q x t ∈ Icc l r) :
    Field J T (fun x t => sideSource A f (S t) (Icc l r) E (e t) (x₀ t) t x (v t) (speed t) (Q x t) (deriv (fun z => Q z t) x)) := by
  let u := fun x t => e t+Q x t
  have eu : Field J T u := ⟨(ce.comp continuous_snd).continuousOn.add cq.cont,fun x hx t => by simp only [u,pe t,cq.per x hx t]⟩
  have en := time_field (J := J) ce pe
  have aa := state_sample Ae eu ur; have ff := state_sample fe eu ur
  have a0 := state_sample Ae en (fun _ _ => er); have f0 := state_sample fe en (fun _ _ => er)
  have du := state_sample Au eu ur; have dx := state_sample Ax eu ur; have dz := state_sample Az eu ur
  have sl : Field J T (fun _ t => slope A f (e t) (x₀ t) t) := ⟨f0.cont.neg.div a0.cont (fun p _ => hn p.2),fun x hx t => congrArg₂ (fun n d : ℝ => -n/d) (f0.per x hx t) (a0.per x hx t)⟩
  have V := time_field (J := J) cv pv; have W := time_field (J := J) cw pw
  refine ⟨((((du.cont.mul ((continuous_fst.continuousOn.mul sl.cont).add V.cont)).add (dx.cont.mul continuous_fst.continuousOn)).add dz.cont).sub W.cont |>.mul cΦ.cont |>.add ((aa.cont.sub a0.cont).mul sl.cont) |>.add (ff.cont.sub f0.cont)),?_⟩
  intro x hx
  have X : Function.Periodic (fun _ : ℝ => x) T := fun _ => rfl
  exact (((((du.per x hx).mul ((X.mul (sl.per x hx)).add (V.per x hx))).add ((dx.per x hx).mul X)).add (dz.per x hx)).sub (W.per x hx) |>.mul (cΦ.per x hx) |>.add (((aa.per x hx).sub (a0.per x hx)).mul (sl.per x hx)) |>.add ((ff.per x hx).sub (f0.per x hx)))
end DiplomPhysical.Pullback.FirstMatch
namespace DiplomPhysical.Pullback.FirstMatch
open Set FirstJet ThirdCoefficients RegularData WeightedSource SideJets LayerSourceJet PhysicalRoot PhysicalProfiles FiniteLayerTime JointCThree DiplomEngine.FirstOrderGeneral.Phase
open scoped ContDiff Topology
structure Fixed (P : EquationData) (φm φp : ℝ → ℝ → ℝ) (p₀ : ℝ → ℝ) (Qm Qp : ℝ → ℝ → ℝ) : Prop where
  pm : ∀ ξ, Function.Periodic (Qm ξ) P.T
  pp : ∀ ξ, Function.Periodic (Qp ξ) P.T
  L : ∀ t, LeftProfile (fun y => P.Am y (P.x0 t) t 0) (φm (P.x0 t) t) (p₀ t) (fun x => Qm x t)
  R : ∀ t, RightProfile (fun y => P.Ap y (P.x0 t) t 0) (φp (P.x0 t) t) (p₀ t) (fun x => Qp x t)
  match0 : ∀ t, deriv (fun x => Qm x t) 0 = deriv (fun x => Qp x t) 0
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem Inputs.ip (i : Inputs P φm φp p₀ E) : InterfacePeriodic P P.Am ∧ InterfacePeriodic P P.Ap :=
  ⟨fun y hy t => i.pAm ((y,P.x0 t,t),0) ⟨⟨hy,(i.h.geometry.interface_inside t).1.le,le_rfl⟩,le_rfl,i.hE.le⟩,
   fun y hy t => i.pAp ((y,P.x0 t,t),0) ⟨⟨hy,le_rfl,(i.h.geometry.interface_inside t).2.le⟩,le_rfl,i.hE.le⟩⟩
theorem Inputs.profiles (i : Inputs P φm φp p₀ E) : ∃ Qm Qp, Fixed P φm φp p₀ Qm Qp := by
  obtain ⟨Qm,Qp,_,_,pm,pp,h⟩ := periodic_matched_decay i.h i.hx i.sAm i.sfm i.hum i.sAp i.sfp i.hup i.ip.1 i.ip.2 i.tr i.ph
  exact ⟨Qm,Qp,pm,pp,fun t => (h t).1,fun t => (h t).2.1,fun t => (h t).2.2.1⟩
noncomputable def layerA (A : Coeff) (x₀ : ℝ → ℝ) (φ Q : ℝ → ℝ → ℝ) (x t : ℝ) := A (φ (x₀ t) t+Q x t) (x₀ t) t 0
noncomputable def layerAx (A : Coeff) (Y : Set ℝ) (x₀ : ℝ → ℝ) (φ Q : ℝ → ℝ → ℝ) (x t : ℝ) := derivWithin (fun y => A y (x₀ t) t 0) Y (φ (x₀ t) t+Q x t) * deriv (fun z => Q z t) x
noncomputable def traceV (A f : Coeff) (l r E b : ℝ) (D : Set (ℝ × ℝ)) (x₀ : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (t : ℝ) := correction A f (box l r E D) D (Function.uncurry φ) b x₀ (x₀ t) t
noncomputable def traceS (A f : Coeff) (x₀ : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (t : ℝ) := slope A f (φ (x₀ t) t) (x₀ t) t
structure SideFacts (J : Set ℝ) (T : ℝ) (a ax H : ℝ → ℝ → ℝ) (s v : ℝ → ℝ) : Prop where
  coeff : Field J T a
  coeff_x : Field J T ax
  rhs : Field J T H
  dx : ∀ t x, x ∈ J → HasDerivWithinAt (fun z => a z t) (ax x t) J x
  cs : Continuous s
  ps : Function.Periodic s T
  cv : Continuous v
  pv : Function.Periodic v T
  bound : ∃ C ≥ 0, ∀ t x, x ∈ J → |a x t| ≤ C
noncomputable abbrev Hm (P : EquationData) (E : ℝ) (φ Q : ℝ → ℝ → ℝ) (x t : ℝ) := profileSource P.Am P.fm P.stateLo P.stateHi E (-1) (leftClosed P.x0) (fun t => Icc (-1) (P.x0 t)) P.x0 φ (fun z => Q z t) x t
noncomputable abbrev Vm (P : EquationData) (E : ℝ) (φ : ℝ → ℝ → ℝ) := traceV P.Am P.fm P.stateLo P.stateHi E (-1) (leftClosed P.x0) P.x0 φ
theorem left_facts (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    SideFacts (Iic 0) P.T (layerA P.Am P.x0 φm Qm) (layerAx P.Am (Icc P.stateLo P.stateHi) P.x0 φm Qm) (Hm P E φm Qm) (traceS P.Am P.fm P.x0 φm) (Vm P E φm) := by
  let J := Iic (0:ℝ)
  let Y := Icc P.stateLo P.stateHi
  let e := fun t => φm (P.x0 t) t
  let u := fun x t => e t+Qm x t
  have hi (t : ℝ) : (P.x0 t,t) ∈ leftClosed P.x0 := ⟨(i.h.geometry.interface_inside t).1.le,le_rfl⟩
  have er (t : ℝ) := i.h.range_m _ (hi t)
  have em (t : ℝ) := i.h.range_m (P.x0 t,t) ⟨(i.h.geometry.interface_inside t).1.le,le_rfl⟩
  have ep (t : ℝ) := i.h.range_p (P.x0 t,t) ⟨le_rfl,(i.h.geometry.interface_inside t).2.le⟩
  have ur (x : ℝ) (hx : x ∈ J) (t : ℝ) : u x t ∈ Y := by
    obtain ⟨lo,up⟩ := (q.L t).amplitude x hx
    dsimp [u,e,Y]; exact ⟨by linarith [(em t).1,(i.tr.in_interval t).1],by linarith [(ep t).2,(i.tr.in_interval t).2]⟩
  have ce := left_trace_c3 i.h i.hx i.sAm i.sfm i.hum
  have pe : Function.Periodic e P.T := fun t => by simpa only [e,i.h.geometry.interface_periodic] using i.h.periodic_m _ (hi t)
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have h23 : (2 : ℕ∞ω) ≤ 3 := by norm_num
  have h13 := h12.trans h23
  have fields {B : Coeff} (cb : ContDiffOn ℝ 2 (full B) (box P.stateLo P.stateHi E (leftClosed P.x0))) (pb : PeriodicData B P.stateLo P.stateHi E P.T (leftClosed P.x0)) :=
    interface_fields (state_interval_nondegenerate i.h) i.hE i.hx.continuous i.h.geometry.interface_periodic (uniqueDiff_left i.h.geometry (i.hx.of_le h13))
      (fun p => by simp only [leftClosed,mem_ofPred_eq,i.h.geometry.interface_periodic]) (S := fun t => Icc (-1) (P.x0 t)) (fun t => hi t) (fun t => uniqueDiffOn_Icc (i.h.geometry.interface_inside t).1 _ (hi t)) (fun _ _ hz => hz) (cb.of_le h12) pb
  obtain ⟨av,au,ax,az⟩ := fields i.hAm i.pAm
  have fv := (fields i.hfm i.pfm).1
  have seg := (physical_segments_c1 i.h i.hx i.sAm i.sfm i.hum i.sAp i.sfp i.hup i.ip.1 i.ip.2 i.tr q.L q.R).1
  have cq : Field J P.T Qm := ⟨negative_segments (fun X hX => (seg X hX.le).continuousOn),fun x _ => q.pm x⟩
  have cu : Field J P.T u := ⟨(ce.continuous.comp continuous_snd).continuousOn.add cq.cont,fun x _ t => by simp only [u,pe t,q.pm x t]⟩
  let g := fun z : ℝ × ℝ => (z.1,P.x0 z.2,z.2)
  have cg : ContDiff ℝ 3 g := contDiff_fst.prodMk ((i.hx.comp contDiff_snd).prodMk contDiff_snd)
  have cΦ := mode_field (A := fun y t => P.Am y (P.x0 t) t 0) (state_interval_nondegenerate i.h) (i.sAm.comp cg.contDiffOn (fun z hz => ⟨hz.1,hi z.2⟩)) av.per ce pe er cq ur (fun x hx t => (q.L t).first_integral x hx)
  have cv := left_correction_trace_continuous i.h i.hE (i.hx.of_le h23) (i.hum.of_le h23) i.hAm i.hfm i.pAm i.pfm
  have pv := (left_correction i.h i.hE (i.hx.of_le h23) (i.hum.of_le h23) i.hAm i.hfm i.pAm i.pfm).2.1
  have hn (t : ℝ) := (i.h.sign_m _ (hi t)).ne'
  have cA := state_sample av cu ur
  have cAu := state_sample au cu ur
  obtain ⟨M,hM,HM⟩ := InterfaceJets.phase_bound i.h.geometry.period_pos av.cont av.per
  refine ⟨cA,⟨cAu.cont.mul cΦ.cont,fun x hx => (cAu.per x hx).mul (cΦ.per x hx)⟩,source_field av fv au ax az ce.continuous pe er hn cv pv (i.hx.of_le h13).continuous_deriv_one (LayerForcing.period_deriv i.h.geometry.interface_periodic) cq cΦ ur,?_,?_,?_,cv,pv,⟨M,hM,fun t x hx => HM _ (ur x hx t) t⟩⟩
  · intro t x hx
    have dz := (coeff_jets (i.hAm.of_le h12) i.hE (ur x hx t) (S := Icc (-1) (P.x0 t)) (hi t) (fun _ hz => hz)).1
    have du := (((q.L t).first_integral x hx).hasDerivWithinAt (s := J)).const_add (e t)
    rw [← ((q.L t).first_integral x hx).deriv] at du
    exact dz.comp x du (fun z hz => ur z hz t)
  · exact ((fv.cont.comp_continuous (ce.continuous.prodMk continuous_id) (fun t => ⟨er t,trivial⟩)).neg).div (av.cont.comp_continuous (ce.continuous.prodMk continuous_id) (fun t => ⟨er t,trivial⟩)) hn
  · intro t; unfold traceS LayerSourceJet.slope; simp only [i.h.geometry.interface_periodic,i.h.periodic_m _ (hi t)]
    exact congrArg₂ (fun n d : ℝ => -n/d) (i.pfm ((e t,P.x0 t,t),0) ⟨⟨er t,hi t⟩,le_rfl,i.hE.le⟩) (i.pAm ((e t,P.x0 t,t),0) ⟨⟨er t,hi t⟩,le_rfl,i.hE.le⟩)
noncomputable abbrev Hp (P : EquationData) (E : ℝ) (φ Q : ℝ → ℝ → ℝ) (x t : ℝ) := profileSource P.Ap P.fp P.stateLo P.stateHi E 1 (rightClosed P.x0) (fun t => Icc (P.x0 t) 1) P.x0 φ (fun z => Q z t) x t
noncomputable abbrev Vp (P : EquationData) (E : ℝ) (φ : ℝ → ℝ → ℝ) := traceV P.Ap P.fp P.stateLo P.stateHi E 1 (rightClosed P.x0) P.x0 φ
theorem right_facts (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    SideFacts (Ici 0) P.T (layerA P.Ap P.x0 φp Qp) (layerAx P.Ap (Icc P.stateLo P.stateHi) P.x0 φp Qp) (Hp P E φp Qp) (traceS P.Ap P.fp P.x0 φp) (Vp P E φp) := by
  let J := Ici (0:ℝ)
  let Y := Icc P.stateLo P.stateHi
  let e := fun t => φp (P.x0 t) t
  let u := fun x t => e t+Qp x t
  have hi (t : ℝ) : (P.x0 t,t) ∈ rightClosed P.x0 := ⟨le_rfl,(i.h.geometry.interface_inside t).2.le⟩
  have er (t : ℝ) := i.h.range_p _ (hi t)
  have em (t : ℝ) := i.h.range_m (P.x0 t,t) ⟨(i.h.geometry.interface_inside t).1.le,le_rfl⟩
  have ep (t : ℝ) := i.h.range_p (P.x0 t,t) ⟨le_rfl,(i.h.geometry.interface_inside t).2.le⟩
  have ur (x : ℝ) (hx : x ∈ J) (t : ℝ) : u x t ∈ Y := by
    obtain ⟨lo,up⟩ := (q.R t).amplitude x hx
    dsimp [u,e,Y]; exact ⟨by linarith [(em t).1,(i.tr.in_interval t).1],by linarith [(ep t).2,(i.tr.in_interval t).2]⟩
  have ce := right_trace_c3 i.h i.hx i.sAp i.sfp i.hup
  have pe : Function.Periodic e P.T := fun t => by simpa only [e,i.h.geometry.interface_periodic] using i.h.periodic_p _ (hi t)
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have h23 : (2 : ℕ∞ω) ≤ 3 := by norm_num
  have h13 := h12.trans h23
  have fields {B : Coeff} (cb : ContDiffOn ℝ 2 (full B) (box P.stateLo P.stateHi E (rightClosed P.x0))) (pb : PeriodicData B P.stateLo P.stateHi E P.T (rightClosed P.x0)) :=
    interface_fields (state_interval_nondegenerate i.h) i.hE i.hx.continuous i.h.geometry.interface_periodic (uniqueDiff_right i.h.geometry (i.hx.of_le h13))
      (fun p => by simp only [rightClosed,mem_ofPred_eq,i.h.geometry.interface_periodic]) (S := fun t => Icc (P.x0 t) 1) (fun t => hi t) (fun t => uniqueDiffOn_Icc (i.h.geometry.interface_inside t).2 _ (hi t)) (fun _ _ hz => hz) (cb.of_le h12) pb
  obtain ⟨av,au,ax,az⟩ := fields i.hAp i.pAp
  have fv := (fields i.hfp i.pfp).1
  have seg := (physical_segments_c1 i.h i.hx i.sAm i.sfm i.hum i.sAp i.sfp i.hup i.ip.1 i.ip.2 i.tr q.L q.R).2
  have cq : Field J P.T Qp := ⟨positive_segments (fun X hX => (seg X hX.le).continuousOn),fun x _ => q.pp x⟩
  have cu : Field J P.T u := ⟨(ce.continuous.comp continuous_snd).continuousOn.add cq.cont,fun x _ t => by simp only [u,pe t,q.pp x t]⟩
  let g := fun z : ℝ × ℝ => (z.1,P.x0 z.2,z.2)
  have cg : ContDiff ℝ 3 g := contDiff_fst.prodMk ((i.hx.comp contDiff_snd).prodMk contDiff_snd)
  have cΦ := mode_field (A := fun y t => P.Ap y (P.x0 t) t 0) (state_interval_nondegenerate i.h) (i.sAp.comp cg.contDiffOn (fun z hz => ⟨hz.1,hi z.2⟩)) av.per ce pe er cq ur (fun x hx t => (q.R t).first_integral x hx)
  have cv := right_correction_trace_continuous i.h i.hE (i.hx.of_le h23) (i.hup.of_le h23) i.hAp i.hfp i.pAp i.pfp
  have pv := (right_correction i.h i.hE (i.hx.of_le h23) (i.hup.of_le h23) i.hAp i.hfp i.pAp i.pfp).2.1
  have hn (t : ℝ) := (i.h.sign_p _ (hi t)).ne
  have cA := state_sample av cu ur
  have cAu := state_sample au cu ur
  obtain ⟨M,hM,HM⟩ := InterfaceJets.phase_bound i.h.geometry.period_pos av.cont av.per
  refine ⟨cA,⟨cAu.cont.mul cΦ.cont,fun x hx => (cAu.per x hx).mul (cΦ.per x hx)⟩,source_field av fv au ax az ce.continuous pe er hn cv pv (i.hx.of_le h13).continuous_deriv_one (LayerForcing.period_deriv i.h.geometry.interface_periodic) cq cΦ ur,?_,?_,?_,cv,pv,⟨M,hM,fun t x hx => HM _ (ur x hx t) t⟩⟩
  · intro t x hx
    have dz := (coeff_jets (i.hAp.of_le h12) i.hE (ur x hx t) (S := Icc (P.x0 t) 1) (hi t) (fun _ hz => hz)).1
    have du := (((q.R t).first_integral x hx).hasDerivWithinAt (s := J)).const_add (e t)
    rw [← ((q.R t).first_integral x hx).deriv] at du
    exact dz.comp x du (fun z hz => ur z hz t)
  · exact ((fv.cont.comp_continuous (ce.continuous.prodMk continuous_id) (fun t => ⟨er t,trivial⟩)).neg).div (av.cont.comp_continuous (ce.continuous.prodMk continuous_id) (fun t => ⟨er t,trivial⟩)) hn
  · intro t; unfold traceS LayerSourceJet.slope; simp only [i.h.geometry.interface_periodic,i.h.periodic_p _ (hi t)]
    exact congrArg₂ (fun n d : ℝ => -n/d) (i.pfp ((e t,P.x0 t,t),0) ⟨⟨er t,hi t⟩,le_rfl,i.hE.le⟩) (i.pAp ((e t,P.x0 t,t),0) ⟨⟨er t,hi t⟩,le_rfl,i.hE.le⟩)
end DiplomPhysical.Pullback.FirstMatch
namespace DiplomPhysical.Pullback.FirstMatch
open Set MeasureTheory Filter FirstJet PhysicalRoot
open scoped Topology intervalIntegral
theorem legal_ftc {A : ℝ → ℝ} {l r e p : ℝ} (c : ContinuousOn A (Icc l r)) (he : e ∈ Icc l r) (hp : p ∈ Ioo l r) :
    HasDerivAt (fun q => ∫ s in e..q, A s) (A p) p := by
  have N := Icc_mem_nhds hp.1 hp.2
  have cp := (c p (Ioo_subset_Icc_self hp)).continuousAt N
  have m := c.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Icc p
  rw [nhdsWithin_eq_nhds.mpr N] at m
  exact intervalIntegral.integral_hasDerivAt_right ((c.mono (uIcc_subset_Icc he (Ioo_subset_Icc_self hp))).intervalIntegrable) m cp
theorem negative_denominator {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) (t : ℝ) :
    layerA P.Ap P.x0 φp Qp 0 t - layerA P.Am P.x0 φm Qm 0 t = deriv (fun p => Diplom.H0 P.Am P.Ap P.x0 φm φp t p) (p₀ t) ∧
    layerA P.Ap P.x0 φp Qp 0 t - layerA P.Am P.x0 φm Qm 0 t < 0 := by
  have ml : (P.x0 t,t) ∈ leftClosed P.x0 := ⟨(i.h.geometry.interface_inside t).1.le,le_rfl⟩
  have mr : (P.x0 t,t) ∈ rightClosed P.x0 := ⟨le_rfl,(i.h.geometry.interface_inside t).2.le⟩
  have em := i.h.range_m _ ml; have ep := i.h.range_p _ mr
  have hp : p₀ t ∈ Ioo P.stateLo P.stateHi := ⟨em.1.trans_lt (i.tr.in_interval t).1,(i.tr.in_interval t).2.trans_le ep.2⟩
  have cm : ContinuousOn (fun y => P.Am y (P.x0 t) t 0) (Icc P.stateLo P.stateHi) := i.sAm.continuousOn.comp (f := fun y => (y,P.x0 t,t)) (continuousOn_id.prodMk continuousOn_const) (fun _ hy => ⟨hy,ml⟩)
  have cp : ContinuousOn (fun y => P.Ap y (P.x0 t) t 0) (Icc P.stateLo P.stateHi) := i.sAp.continuousOn.comp (f := fun y => (y,P.x0 t,t)) (continuousOn_id.prodMk continuousOn_const) (fun _ hy => ⟨hy,mr⟩)
  have D : HasDerivAt (fun p => Diplom.H0 P.Am P.Ap P.x0 φm φp t p) (P.Ap (p₀ t) (P.x0 t) t 0 - P.Am (p₀ t) (P.x0 t) t 0) (p₀ t) := (legal_ftc cp ep hp).sub (legal_ftc cm em hp)
  have eqm : φm (P.x0 t) t + Qm 0 t = p₀ t := by linarith only [(q.L t).match_value]
  have eqp : φp (P.x0 t) t + Qp 0 t = p₀ t := by linarith only [(q.R t).match_value]
  simp only [layerA,eqm,eqp,← D.deriv]; exact ⟨trivial,i.tr.deriv_neg t⟩
end DiplomPhysical.Pullback.FirstMatch
namespace DiplomPhysical.Pullback.FirstMatch
open Set MeasureTheory Filter HalfLineResponse
open scoped Topology intervalIntegral
noncomputable def massP (H : ℝ → ℝ → ℝ) (t : ℝ) := ∫ x in Ioi (0:ℝ), H x t
noncomputable def massM (H : ℝ → ℝ → ℝ) (t : ℝ) := ∫ x in Iic (0:ℝ), H x t
theorem positive_mass {H : ℝ → ℝ → ℝ} {T B k : ℝ} (f : Field (Ici 0) T H) (hk : 0 < k) (bd : ∀ t x, 0 ≤ x → |H x t| ≤ B*Real.exp (-k*x)) :
    Continuous (massP H) ∧ Function.Periodic (massP H) T ∧ ∀ t, IntegrableOn (fun x => H x t) (Ioi 0) := by
  obtain ⟨cg,pg,_⟩ := family_flux f.cont hk bd f.per
  have c : Continuous (fun t => tailFlux (fun x => H x t) 0) := cg.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨show (0:ℝ) ≤ 0 from le_rfl,trivial⟩)
  have p := pg 0 le_rfl
  refine ⟨?_,fun t => ?_,fun t => tail_integrable (f.cont.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hx => ⟨hx,trivial⟩)) hk (bd t) le_rfl⟩
  · unfold massP; simpa only [tailFlux,Pi.neg_def,neg_neg] using c.neg
  · exact neg_injective (p t)
theorem negative_mass {H : ℝ → ℝ → ℝ} {T B k : ℝ} (f : Field (Iic 0) T H) (hk : 0 < k) (bd : ∀ t x, x ≤ 0 → |H x t| ≤ B*Real.exp (-k*|x|)) :
    Continuous (massM H) ∧ Function.Periodic (massM H) T ∧ ∀ t, IntegrableOn (fun x => H x t) (Iic 0) := by
  let F := fun x t => H (-x) t
  have c : Field (Ici 0) T F := ⟨f.cont.comp (f := fun p : ℝ × ℝ => (-p.1,p.2)) (continuous_fst.neg.prodMk continuous_snd).continuousOn (fun p hp => ⟨show -p.1 ≤ 0 from neg_nonpos.mpr (show 0 ≤ p.1 from hp.1),trivial⟩),fun x hx => f.per _ (show -x ≤ 0 from neg_nonpos.mpr (show 0 ≤ x from hx))⟩
  obtain ⟨cm,pm,im⟩ := positive_mass c hk (fun t x hx => by simpa only [F,abs_neg,abs_of_nonneg hx] using bd t (-x) (neg_nonpos.mpr hx))
  have eqm : massP F = massM H := funext fun t => by simpa only [massP,massM,F,neg_zero] using integral_comp_neg_Ioi (0:ℝ) (fun x => H x t)
  rw [eqm] at cm pm
  refine ⟨cm,pm,fun t => ?_⟩
  have ic : IntegrableOn (fun x => F x t) (Ici (-(0:ℝ))) := by rw [neg_zero]; exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (im t)
  simpa only [F,neg_neg] using ic.comp_neg_Iic
noncomputable def level (am ap Hm Hp : ℝ → ℝ → ℝ) (sm sp vm vp : ℝ → ℝ) (t : ℝ) :=
  (sm t-sp t + ap 0 t*vp t-am 0 t*vm t + massM Hm t + massP Hp t)/(ap 0 t-am 0 t)
theorem level_iff {am ap Hm Hp : ℝ → ℝ → ℝ} {sm sp vm vp : ℝ → ℝ} {t z : ℝ} (hn : ap 0 t-am 0 t ≠ 0) :
    z = level am ap Hm Hp sm sp vm vp t ↔ sm t+(am 0 t*(z-vm t)+massM Hm t) = sp t+(ap 0 t*(z-vp t)-massP Hp t) := by
  unfold level; rw [eq_div_iff hn]; constructor <;> intro h <;> linarith only [h]
theorem level_regular {T B k : ℝ} {am ap axm axp Hm Hp : ℝ → ℝ → ℝ} {sm sp vm vp : ℝ → ℝ}
    (m : SideFacts (Iic 0) T am axm Hm sm vm) (p : SideFacts (Ici 0) T ap axp Hp sp vp) (hk : 0 < k)
    (bm : ∀ t x, x ≤ 0 → |Hm x t| ≤ B*Real.exp (-k*|x|)) (bp : ∀ t x, 0 ≤ x → |Hp x t| ≤ B*Real.exp (-k*x))
    (hn : ∀ t, ap 0 t-am 0 t ≠ 0) : Continuous (level am ap Hm Hp sm sp vm vp) ∧ Function.Periodic (level am ap Hm Hp sm sp vm vp) T := by
  obtain ⟨cm,pm,_⟩ := negative_mass m.rhs hk bm
  obtain ⟨cp,pp,_⟩ := positive_mass p.rhs hk bp
  have zero : (0:ℝ) ≤ 0 := le_rfl
  have ca : Continuous (am 0) := m.coeff.cont.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨zero,trivial⟩)
  have cb : Continuous (ap 0) := p.coeff.cont.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨zero,trivial⟩)
  refine ⟨(((((m.cs.sub p.cs).add (cb.mul p.cv)).sub (ca.mul m.cv)).add cm).add cp |>.div (cb.sub ca) hn),?_⟩
  intro t; simp only [level,m.ps t,p.ps t,m.pv t,p.pv t,m.coeff.per 0 zero t,p.coeff.per 0 zero t,pm t,pp t]
end DiplomPhysical.Pullback.FirstMatch
namespace DiplomPhysical.Pullback.FirstMatch
open Set HalfLineResponse WeightedSource
structure JetOn (J : Set ℝ) (T : ℝ) (a ax H Y V : ℝ → ℝ → ℝ) : Prop where
  value : Field J T Y
  slope : Field J T V
  spatial : ∀ t x, x ∈ J → HasDerivWithinAt (fun z => Y z t) (V x t) J x ∧
    HasDerivWithinAt (fun z => V z t) (ax x t*Y x t+a x t*V x t+H x t) J x
structure Matched (T : ℝ) (am ap axm axp hm hp : ℝ → ℝ → ℝ) (sm sp vm vp p₁ : ℝ → ℝ) (Ym Yp Vm Vp : ℝ → ℝ → ℝ) : Prop where
  continuous_level : Continuous p₁
  periodic_level : Function.Periodic p₁ T
  formula : p₁ = level am ap hm hp sm sp vm vp
  minus : JetOn (Iic 0) T am axm hm Ym Vm
  plus : JetOn (Ici 0) T ap axp hp Yp Vp
  values : ∀ t, vm t+Ym 0 t = p₁ t ∧ vp t+Yp 0 t = p₁ t
  derivatives : ∀ t, sm t + Vm 0 t = sp t + Vp 0 t
  decay : ∃ C > 0, ∃ k > 0, ∀ t x, (x ≤ 0 → |Ym x t| + |Vm x t| ≤ C*Real.exp (-k*|x|)) ∧
    (0 ≤ x → |Yp x t| + |Vp x t| ≤ C*Real.exp (-k*|x|))
theorem coupled {T B k R μ : ℝ} {am ap axm axp hm hp : ℝ → ℝ → ℝ} {sm sp vm vp : ℝ → ℝ}
    (m : SideFacts (Iic 0) T am axm hm sm vm) (p : SideFacts (Ici 0) T ap axp hp sp vp)
    (hT : 0 < T) (hB : 0 ≤ B) (hk : 0 < k) (hR : 0 ≤ R) (hμ : 0 < μ)
    (bm : ∀ t x, x ≤ 0 → |hm x t| ≤ B*Real.exp (-k*|x|)) (bp : ∀ t x, 0 ≤ x → |hp x t| ≤ B*Real.exp (-k*x))
    (tm : ∀ t x, x ≤ -R → μ ≤ am x t) (tp : ∀ t x, R ≤ x → ap x t ≤ -μ) (hn : ∀ t, ap 0 t-am 0 t ≠ 0) :
    let z := level am ap hm hp sm sp vm vp
    let dm := fun t => z t-vm t
    let dp := fun t => z t-vp t
    Matched T am ap axm axp hm hp sm sp vm vp z (leftY am hm dm) (outwardY ap hp dp) (leftV am hm dm) (outwardV ap hp dp) := by
  let z := level am ap hm hp sm sp vm vp
  let dm := fun t => z t-vm t
  let dp := fun t => z t-vp t
  obtain ⟨cz,pz⟩ := level_regular m p hk bm bp hn
  have cm : Continuous dm := cz.sub m.cv
  have cp : Continuous dp := cz.sub p.cv
  have pm : Function.Periodic dm T := pz.sub m.pv
  have pp : Function.Periodic dp T := pz.sub p.pv
  obtain ⟨cmY,cmV,pmY,hm0,jm⟩ := left_jet m.coeff.cont m.rhs.cont cm m.coeff.per m.rhs.per pm m.dx hk bm
  obtain ⟨cpY,cpV,ppY,hp0,jp⟩ := outward_jet p.coeff.cont p.rhs.cont cp p.coeff.per p.rhs.per pp p.dx hk bp
  refine ⟨cz,pz,rfl,⟨⟨cmY,fun x hx => (pmY x hx).1⟩,⟨cmV,fun x hx => (pmY x hx).2⟩,jm⟩,⟨⟨cpY,fun x hx => (ppY x hx).1⟩,⟨cpV,fun x hx => (ppY x hx).2⟩,jp⟩,?_,?_,?_⟩
  · intro t; change vm t + leftY am hm dm 0 t = z t ∧ vp t + outwardY ap hp dp 0 t = z t; rw [(hm0 t).1,(hp0 t).1]; dsimp only [dm,dp]; constructor <;> ring
  · intro t; change sm t + leftV am hm dm 0 t = sp t + outwardV ap hp dp 0 t
    rw [(hm0 t).2,(hp0 t).2]; exact (level_iff (hn t)).mp rfl
  · obtain ⟨A,hA,ab⟩ := m.bound; obtain ⟨A',hA',ab'⟩ := p.bound
    obtain ⟨D,hD,db⟩ := bounded_phase hT cm pm; obtain ⟨D',hD',db'⟩ := bounded_phase hT cp pp
    let M := max A A'; let N := max D D'
    have hM := hA.trans (le_max_left A A'); have hN := hD.trans (le_max_left D D')
    have lm := left_decay m.coeff.cont hM hB hN hR hμ hk (fun t x hx => (ab t x hx).trans (le_max_left A A')) tm bm (fun t => (db t).trans (le_max_left D D'))
    have lp := outward_decay p.coeff.cont hM hB hN hR hμ hk (fun t x hx => (ab' t x hx).trans (le_max_right A A')) tp bp (fun t => (db' t).trans (le_max_right D D'))
    let l := min μ k/2
    let C := 1+(1+M)*(Real.exp ((M+μ)*R)*(N+(B/k)/(μ-l)))+B/k
    refine ⟨max 1 C,zero_lt_one.trans_le (le_max_left ..),l,half_pos (lt_min hμ hk),fun t x => ⟨fun hx => (lm t x hx).trans (mul_le_mul_of_nonneg_right (le_max_right 1 C) (Real.exp_pos _).le),?_⟩⟩
    intro hx; rw [abs_of_nonneg hx]; exact (lp t x hx).trans (mul_le_mul_of_nonneg_right (le_max_right 1 C) (Real.exp_pos _).le)
end DiplomPhysical.Pullback.FirstMatch
namespace DiplomPhysical.Pullback.FirstMatch
open Set HalfLineResponse WeightedSource LayerTailSign
noncomputable def physicalLevel (P : EquationData) (E : ℝ) (φm φp Qm Qp : ℝ → ℝ → ℝ) :=
  level (layerA P.Am P.x0 φm Qm) (layerA P.Ap P.x0 φp Qp) (Hm P E φm Qm) (Hp P E φp Qp)
    (traceS P.Am P.fm P.x0 φm) (traceS P.Ap P.fp P.x0 φp) (Vm P E φm) (Vp P E φp)
def PhysicalMatched (P : EquationData) (E : ℝ) (φm φp Qm Qp : ℝ → ℝ → ℝ) (z : ℝ → ℝ) (Ym Yp Wm Wp : ℝ → ℝ → ℝ) :=
  Matched P.T (layerA P.Am P.x0 φm Qm) (layerA P.Ap P.x0 φp Qp)
    (layerAx P.Am (Icc P.stateLo P.stateHi) P.x0 φm Qm) (layerAx P.Ap (Icc P.stateLo P.stateHi) P.x0 φp Qp)
    (Hm P E φm Qm) (Hp P E φp Qp) (traceS P.Am P.fm P.x0 φm) (traceS P.Ap P.fp P.x0 φp)
    (Vm P E φm) (Vp P E φp) z Ym Yp Wm Wp
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem physical_first_order_of_fixed (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    let z := physicalLevel P E φm φp Qm Qp
    let am := layerA P.Am P.x0 φm Qm
    let ap := layerA P.Ap P.x0 φp Qp
    let hm := Hm P E φm Qm
    let hp := Hp P E φp Qp
    let dm := fun t => z t - Vm P E φm t
    let dp := fun t => z t - Vp P E φp t
    PhysicalMatched P E φm φp Qm Qp z (leftY am hm dm) (outwardY ap hp dp) (leftV am hm dm) (outwardV ap hp dp) := by
  obtain ⟨B,hB,k,hk,bd⟩ := physical_source_decay i.h i.hE i.hx i.hum i.hup i.hAm i.sAm i.pAm i.hfm i.sfm i.pfm i.hAp i.sAp i.pAp i.hfp i.sfp i.pfp i.tr i.ph
  obtain ⟨R,hR,μ,hμ,sgn⟩ := physical_tail_sign i.h i.hx i.sAm i.sfm i.hum i.sAp i.sfp i.hup i.ip.1 i.ip.2 i.tr i.ph
  exact coupled (left_facts i q) (right_facts i q) i.h.geometry.period_pos hB.le hk hR.le hμ
    (fun t => (bd t _ _ (q.L t) (q.R t)).1) (fun t x hx => by simpa only [abs_of_nonneg hx] using (bd t _ _ (q.L t) (q.R t)).2 x hx)
    (fun t => (sgn t _ _ (q.L t) (q.R t)).1) (fun t => (sgn t _ _ (q.L t) (q.R t)).2)
    (fun t => (negative_denominator i q t).2.ne)
theorem physical_first_order (i : Inputs P φm φp p₀ E) :
    ∃ Qm Qp, Fixed P φm φp p₀ Qm Qp ∧ ∃ z Ym Yp Wm Wp, PhysicalMatched P E φm φp Qm Qp z Ym Yp Wm Wp := by
  obtain ⟨Qm,Qp,q⟩ := i.profiles
  exact ⟨Qm,Qp,q,_,_,_,_,_,physical_first_order_of_fixed i q⟩
end DiplomPhysical.Pullback.FirstMatch
open Set Filter
open scoped Topology

open Set Filter
open scoped Topology
namespace DiplomPhysical.RangeAudit
noncomputable section
end
end DiplomPhysical.RangeAudit
