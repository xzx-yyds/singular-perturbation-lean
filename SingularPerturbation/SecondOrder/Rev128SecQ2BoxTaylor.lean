import SingularPerturbation.SecondOrder.Rev128SecQ2Taylor

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularSideSolver
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.SideJets
open ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
theorem abs_sub_le_of_abs_deriv_le {f f' : ℝ → ℝ} {a b C : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hC : ∀ x ∈ Ioo a b, |f' x| ≤ C) :
    |f b - f a| ≤ C * (b - a) := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (f := f) (f' := f') hab hcont hd
  have hpos : (0 : ℝ) < b - a := sub_pos.mpr hab
  have h1 : |f b - f a| = |f' c| * (b - a) := by
    rw [hslope, abs_div, abs_of_pos hpos]
    field_simp
  rw [h1]
  exact mul_le_mul_of_nonneg_right (hC c hc) hpos.le
theorem abs_sub_slope_taylor_one {f f' : ℝ → ℝ} {a b c₁ C : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hC : ∀ x ∈ Ioo a b, |f' x - c₁| ≤ C) :
    |f b - f a - (b - a) * c₁| ≤ C * (b - a) := by
  set g : ℝ → ℝ := f - fun y => y * c₁ with hg
  have hgval : ∀ y, g y = f y - y * c₁ := fun y => rfl
  have hcontg : ContinuousOn g (Icc a b) := by
    refine hcont.sub ?_
    exact (continuousOn_id.mul continuousOn_const : ContinuousOn (fun y : ℝ => y * c₁) (Icc a b))
  have hdg : ∀ x ∈ Ioo a b, HasDerivAt g (f' x - c₁) x := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ => y * c₁) c₁ x := by
      simpa using (hasDerivAt_id x).mul_const c₁
    exact (hd x hx).sub h1
  have h := abs_sub_le_of_abs_deriv_le hab hcontg hdg hC
  have hval : g b - g a = f b - f a - (b - a) * c₁ := by
    rw [hgval, hgval]; ring
  rwa [hval] at h
theorem abs_sub_slope_taylor_two {f f' f'' : ℝ → ℝ} {a b c₂ C : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hcont' : ContinuousOn f' (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hd' : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    (hC : ∀ x ∈ Ioo a b, |f'' x - c₂| ≤ C) :
    |f b - f a - (b - a) * f' a - (b - a) ^ 2 / 2 * c₂| ≤ C * (b - a) ^ 2 := by

  set ψ : ℝ → ℝ := f' - fun y => (y - a) * c₂ with hψ
  have hψval : ∀ y, ψ y = f' y - (y - a) * c₂ := fun y => rfl
  have hψcont : ContinuousOn ψ (Icc a b) := by
    refine hcont'.sub ?_
    exact ((continuousOn_id.sub continuousOn_const).mul continuousOn_const :
      ContinuousOn (fun y : ℝ => (y - a) * c₂) (Icc a b))
  have hψd : ∀ x ∈ Ioo a b, HasDerivAt ψ (f'' x - c₂) x := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ => (y - a) * c₂) c₂ x := by
      simpa using ((hasDerivAt_id x).sub_const a).mul_const c₂
    exact (hd' x hx).sub h1

  have hψb : ∀ y ∈ Ioo a b, |ψ y - ψ a| ≤ C * (y - a) := by
    intro y hy
    have hy1 : a < y := hy.1
    have hcont2 : ContinuousOn ψ (Icc a y) := hψcont.mono (Icc_subset_Icc le_rfl hy.2.le)
    have hd2 : ∀ x ∈ Ioo a y, HasDerivAt ψ (f'' x - c₂) x :=
      fun x hx => hψd x ⟨hx.1, hx.2.trans_le hy.2.le⟩
    have hC2 : ∀ x ∈ Ioo a y, |f'' x - c₂| ≤ C :=
      fun x hx => hC x ⟨hx.1, hx.2.trans_le hy.2.le⟩
    exact abs_sub_le_of_abs_deriv_le hy1 hcont2 hd2 hC2

  set φ : ℝ → ℝ := f - fun y => f a + (y - a) * f' a + (y - a) ^ 2 / 2 * c₂ with hφ
  have hφval : ∀ y, φ y = f y - f a - (y - a) * f' a - (y - a) ^ 2 / 2 * c₂ := by
    intro y
    simp only [hφ, Pi.sub_apply]
    ring
  have hφcont : ContinuousOn φ (Icc a b) := by
    refine hcont.sub ?_
    have h1 : ContinuousOn (fun y : ℝ => (y - a) * f' a) (Icc a b) :=
      (continuousOn_id.sub continuousOn_const).mul continuousOn_const
    have h2 : ContinuousOn (fun y : ℝ => (y - a) ^ 2 / 2 * c₂) (Icc a b) :=
      (((continuousOn_id.sub continuousOn_const).pow 2).div_const 2).mul continuousOn_const
    exact (continuousOn_const.add h1).add h2
  have hφd : ∀ x ∈ Ioo a b, HasDerivAt φ (ψ x - ψ a) x := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ => f a + (y - a) * f' a + (y - a) ^ 2 / 2 * c₂)
        (f' a + (x - a) * c₂) x := by
      have h2 : HasDerivAt (fun y : ℝ => (y - a) * f' a) (f' a) x := by
        simpa using ((hasDerivAt_id x).sub_const a).mul_const (f' a)
      have h3 : HasDerivAt (fun y : ℝ => (y - a) ^ 2 / 2 * c₂) ((x - a) * c₂) x := by
        have h4 : HasDerivAt (fun y : ℝ => (y - a) ^ 2) (2 * (x - a)) x := by
          have hp := (hasDerivAt_pow 2 (x - a)).comp x ((hasDerivAt_id x).sub_const a)
          convert hp using 1
          · ext y; simp
          · norm_num
        have h5 : HasDerivAt (fun y : ℝ => (y - a) ^ 2 / 2) ((2 * (x - a)) / 2) x :=
          h4.div_const 2
        have h6 : HasDerivAt (fun y : ℝ => (y - a) ^ 2 / 2 * c₂) ((2 * (x - a)) / 2 * c₂) x :=
          h5.mul_const c₂
        convert h6 using 1
        ring
      have h7 := (hasDerivAt_const (x := x) (c := f a)).add (h2.add h3)
      convert h7 using 1
      · ext y; simp only [Pi.add_apply]; ring
      · ring
    have h := (hd x hx).sub h1
    refine h.congr_deriv ?_
    rw [hψval, hψval]
    ring
  have hφb : ∀ y ∈ Ioo a b, |ψ y - ψ a| ≤ C * (b - a) := by
    intro y hy
    have h1 := hψb y hy
    have hCnn : 0 ≤ C := by
      have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
      have h1 := hC ((a + b) / 2) hmid
      have h2 := abs_nonneg (f'' ((a + b) / 2) - c₂)
      linarith
    have h2 : C * (y - a) ≤ C * (b - a) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hy.2.le a) hCnn
    linarith
  have h := abs_sub_le_of_abs_deriv_le hab hφcont hφd hφb
  have hval : φ b - φ a = f b - f a - (b - a) * f' a - (b - a) ^ 2 / 2 * c₂ := by
    rw [hφval, hφval]; ring
  rw [hval] at h
  have heq : C * (b - a) * (b - a) = C * (b - a) ^ 2 := by ring
  rwa [heq] at h
def boxT (P : EquationData) (E : ℝ) (side : Side) (t : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  (Icc P.stateLo P.stateHi ×ˢ sideInterval P side t) ×ˢ Icc 0 E
def sliceT (t : ℝ) : ((ℝ × ℝ) × ℝ) → (ℝ × (ℝ × ℝ)) × ℝ :=
  fun q => ((q.1.1, (q.1.2, t)), q.2)
noncomputable def asl (P : EquationData) (side : Side) (t : ℝ) : ((ℝ × ℝ) × ℝ) → ℝ :=
  fun q => sideA P side q.1.1 q.1.2 t q.2
noncomputable def fsl (P : EquationData) (side : Side) (t : ℝ) : ((ℝ × ℝ) × ℝ) → ℝ :=
  fun q => sideF P side q.1.1 q.1.2 t q.2
theorem sliceT_contDiff (t : ℝ) : ContDiff ℝ ∞ (sliceT t) := by
  have h1 : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => q.1.1) := contDiff_fst.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => q.1.2) := contDiff_snd.comp contDiff_fst
  have h3 : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => q.2) := contDiff_snd
  exact (h1.prodMk (h2.prodMk contDiff_const)).prodMk h3
theorem sliceT_mapsTo (side : Side) (t : ℝ) :
    MapsTo (sliceT t) (boxT P E side t)
      (box P.stateLo P.stateHi E (sideDomain P side)) := by
  rintro ⟨⟨u, x⟩, e⟩ ⟨⟨hu, hx⟩, he⟩
  have hxd : (x, t) ∈ sideDomain P side := by
    have h2 := hx
    rwa [← slice_set_eq_sideInterval (P := P) (side := side) t] at h2
  exact ⟨⟨hu, hxd⟩, he⟩
theorem asl_contDiffOn (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ) :
    ContDiffOn ℝ 4 (asl P side t) (boxT P E side t) := by
  have hA : ContDiffOn ℝ 4 (full (sideA P side))
      (box P.stateLo P.stateHi E (sideDomain P side)) := by
    cases side with
    | minus => exact i.hAm4
    | plus => exact i.hAp4
  have hslice : ContDiffOn ℝ 4 (sliceT t) (boxT P E side t) :=
    (sliceT_contDiff t).contDiffOn.of_le (by norm_num)
  have h := hA.comp hslice (sliceT_mapsTo (P := P) (E := E) side t)
  refine h.congr ?_
  intro q _
  rfl
theorem fsl_contDiffOn (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ) :
    ContDiffOn ℝ 3 (fsl P side t) (boxT P E side t) := by
  have hf : ContDiffOn ℝ 3 (full (sideF P side))
      (box P.stateLo P.stateHi E (sideDomain P side)) := by
    cases side with
    | minus => exact i.hfm3
    | plus => exact i.hfp3
  have hslice : ContDiffOn ℝ 3 (sliceT t) (boxT P E side t) :=
    (sliceT_contDiff t).contDiffOn.of_le (by norm_num)
  have h := hf.comp hslice (sliceT_mapsTo (P := P) (E := E) side t)
  refine h.congr ?_
  intro q _
  rfl
theorem boxT_uniqueDiff (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ) :
    UniqueDiffOn ℝ (boxT P E side t) :=
  ((uniqueDiffOn_Icc (stateLo_lt_stateHi i)).prod
    (sideInterval_uniqueDiff i.toInputs.h.geometry.interface_inside side t)).prod (uniqueDiffOn_Icc i.toInputs.hE)
theorem slotE_hasDerivAt {F : ((ℝ × ℝ) × ℝ) → ℝ} {L : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ}
    {l r : ℝ} {J : Set ℝ} {E : ℝ} {q : (ℝ × ℝ) × ℝ}
    (hqr : q.1.1 ∈ Icc l r) (hqx : q.1.2 ∈ J)
    (hF : HasFDerivWithinAt F L ((Icc l r ×ˢ J) ×ˢ Icc 0 E) q)
    (he0 : 0 < q.2) (he : q.2 < E) :
    HasDerivAt (fun e => F (q.1, e)) (L ((0, 0), 1)) q.2 := by
  have hcurve : HasDerivWithinAt (fun e : ℝ => (q.1, e)) ((0, 0), (1 : ℝ)) (Icc 0 E) q.2 :=
    (hasDerivAt_const q.2 q.1).hasDerivWithinAt.prodMk (hasDerivAt_id q.2).hasDerivWithinAt
  have hmaps : MapsTo (fun e : ℝ => (q.1, e)) (Icc 0 E) ((Icc l r ×ˢ J) ×ˢ Icc 0 E) := by
    intro e he
    exact ⟨⟨hqr, hqx⟩, he⟩
  have hcomp := hF.comp_hasDerivWithinAt (x := q.2) (f := fun e : ℝ => (q.1, e)) hcurve hmaps
  exact hcomp.hasDerivAt (Icc_mem_nhds he0 he)
theorem slotX_hasDerivAt {F : ((ℝ × ℝ) × ℝ) → ℝ} {L : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ}
    {l r : ℝ} {J : Set ℝ} {E : ℝ} {q : (ℝ × ℝ) × ℝ}
    (hqr : q.1.1 ∈ Icc l r) (hqe : q.2 ∈ Icc 0 E)
    (hF : HasFDerivWithinAt F L ((Icc l r ×ˢ J) ×ˢ Icc 0 E) q) (hqx : q.1.2 ∈ interior J) :
    HasDerivAt (fun x => F ((q.1.1, x), q.2)) (L ((0, 1), 0)) q.1.2 := by
  have hcurve : HasDerivWithinAt (fun y : ℝ => ((q.1.1, y), q.2)) ((0, 1), (0 : ℝ)) J q.1.2 :=
    ((hasDerivAt_const q.1.2 q.1.1).prodMk (hasDerivAt_id q.1.2)).hasDerivWithinAt.prodMk
      (hasDerivAt_const q.1.2 q.2).hasDerivWithinAt
  have hmaps : MapsTo (fun y : ℝ => ((q.1.1, y), q.2)) J ((Icc l r ×ˢ J) ×ˢ Icc 0 E) := by
    intro y hy
    exact ⟨⟨hqr, hy⟩, hqe⟩
  have hcomp := hF.comp_hasDerivWithinAt (x := q.1.2)
    (f := fun y : ℝ => ((q.1.1, y), q.2)) hcurve hmaps
  exact hcomp.hasDerivAt (mem_interior_iff_mem_nhds.mp hqx)
theorem slotU_hasDerivAt {F : ((ℝ × ℝ) × ℝ) → ℝ} {L : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ}
    {l r : ℝ} {J : Set ℝ} {E : ℝ} {q : (ℝ × ℝ) × ℝ}
    (hqx : q.1.2 ∈ J) (hqe : q.2 ∈ Icc 0 E)
    (hF : HasFDerivWithinAt F L ((Icc l r ×ˢ J) ×ˢ Icc 0 E) q)
    (hqr : q.1.1 ∈ interior (Icc l r)) :
    HasDerivAt (fun u => F ((u, q.1.2), q.2)) (L ((1, 0), 0)) q.1.1 := by
  have hcurve : HasDerivWithinAt (fun y : ℝ => ((y, q.1.2), q.2)) ((1, 0), (0 : ℝ))
      (Icc l r) q.1.1 :=
    ((hasDerivAt_id q.1.1).prodMk (hasDerivAt_const q.1.1 q.1.2)).hasDerivWithinAt.prodMk
      (hasDerivAt_const q.1.1 q.2).hasDerivWithinAt
  have hmaps : MapsTo (fun y : ℝ => ((y, q.1.2), q.2)) (Icc l r) ((Icc l r ×ˢ J) ×ˢ Icc 0 E) := by
    intro y hy
    exact ⟨⟨hy, hqx⟩, hqe⟩
  have hcomp := hF.comp_hasDerivWithinAt (x := q.1.1)
    (f := fun y : ℝ => ((y, q.1.2), q.2)) hcurve hmaps
  exact hcomp.hasDerivAt (mem_interior_iff_mem_nhds.mp hqr)
theorem direction_two_continuousOn {F : ((ℝ × ℝ) × ℝ) → ℝ}
    {K : Set ((ℝ × ℝ) × ℝ)} {v w : (ℝ × ℝ) × ℝ}
    (hK : UniqueDiffOn ℝ K) (hF : ContDiffOn ℝ 3 F K) :
    ContinuousOn (fun q => direction K (direction K F v) w q) K := by
  have h1 : ContDiffOn ℝ 2 (direction K F v) K := direction_smooth hK (n := 2) hF v
  have h2 : ContDiffOn ℝ 1 (direction K (direction K F v) w) K := direction_smooth hK (n := 1) h1 w
  exact h2.continuousOn
theorem abs_sub_slope_taylor_one_left {f f' : ℝ → ℝ} {a b C : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hC : ∀ x ∈ Ioo a b, |f' x - f' b| ≤ C) :
    |f a - f b - (a - b) * f' b| ≤ C * (b - a) := by

  set g : ℝ → ℝ := fun y => f (a + b - y) with hg
  set g' : ℝ → ℝ := fun y => -f' (a + b - y) with hg'
  have hcontg : ContinuousOn g (Icc a b) := by
    have h1 : ContinuousOn (fun y : ℝ => a + b - y) (Icc a b) :=
      continuousOn_const.sub continuousOn_id
    exact hcont.comp h1 (fun y hy => ⟨by linarith [hy.2], by linarith [hy.1]⟩)
  have hdg : ∀ y ∈ Ioo a b, HasDerivAt g (g' y) y := by
    intro y hy
    have hlin : HasDerivAt (fun z : ℝ => a + b - z) (-1) y := by
      simpa using (hasDerivAt_id y).const_sub (a + b)
    have himg : a + b - y ∈ Ioo a b := ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩
    have h := (hd _ himg).comp y hlin
    convert h using 1
    · ext z; rfl
    · ring
  have hCg : ∀ y ∈ Ioo a b, |g' y - g' a| ≤ C := by
    intro y hy
    have h1 : g' y - g' a = -(f' (a + b - y) - f' b) := by
      simp only [hg']; ring
    rw [h1, abs_neg]
    exact hC _ ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩
  have h := abs_sub_slope_taylor_one hab hcontg hdg hCg
  have hga : g' a = -(f' b) := by simp only [hg']; ring_nf
  have hval : g b - g a - (b - a) * g' a = f a - f b - (a - b) * f' b := by
    simp only [hg, hga]; ring
  rw [hval] at h
  exact h
theorem abs_sub_slope_taylor_two_left {f f' f'' : ℝ → ℝ} {a b c C : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hcont' : ContinuousOn f' (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hd' : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    (hC : ∀ x ∈ Ioo a b, |f'' x - c| ≤ C) :
    |f a - f b - (a - b) * f' b - (a - b) ^ 2 / 2 * c| ≤ C * (b - a) ^ 2 := by
  set g : ℝ → ℝ := fun y => f (a + b - y) with hg
  set g' : ℝ → ℝ := fun y => -f' (a + b - y) with hg'
  set g'' : ℝ → ℝ := fun y => f'' (a + b - y) with hg''
  have hcontg : ContinuousOn g (Icc a b) := by
    have h1 : ContinuousOn (fun y : ℝ => a + b - y) (Icc a b) :=
      continuousOn_const.sub continuousOn_id
    exact hcont.comp h1 (fun y hy => ⟨by linarith [hy.2], by linarith [hy.1]⟩)
  have hcontg' : ContinuousOn g' (Icc a b) := by
    have h1 : ContinuousOn (fun y : ℝ => a + b - y) (Icc a b) :=
      continuousOn_const.sub continuousOn_id
    exact (hcont'.comp h1 (fun y hy => ⟨by linarith [hy.2], by linarith [hy.1]⟩)).neg
  have hdg : ∀ y ∈ Ioo a b, HasDerivAt g (g' y) y := by
    intro y hy
    have hlin : HasDerivAt (fun z : ℝ => a + b - z) (-1) y := by
      simpa using (hasDerivAt_id y).const_sub (a + b)
    have himg : a + b - y ∈ Ioo a b := ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩
    have h := (hd _ himg).comp y hlin
    convert h using 1
    · ext z; rfl
    · ring
  have hdg' : ∀ y ∈ Ioo a b, HasDerivAt g' (g'' y) y := by
    intro y hy
    have hlin : HasDerivAt (fun z : ℝ => a + b - z) (-1) y := by
      simpa using (hasDerivAt_id y).const_sub (a + b)
    have himg : a + b - y ∈ Ioo a b := ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩
    have h2 : HasDerivAt (fun z : ℝ => -f' z) (-f'' (a + b - y)) (a + b - y) :=
      (hd' _ himg).neg
    have h3 := h2.comp y hlin
    convert h3 using 1
    · ext z; rfl
    · ring
  have hCg : ∀ y ∈ Ioo a b, |g'' y - c| ≤ C := by
    intro y hy
    exact hC _ ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩
  have h := abs_sub_slope_taylor_two hab hcontg hcontg' hdg hdg' hCg
  have hga : g' a = -(f' b) := by simp only [hg']; ring_nf
  have hval : g b - g a - (b - a) * g' a - (b - a) ^ 2 / 2 * c
      = f a - f b - (a - b) * f' b - (a - b) ^ 2 / 2 * c := by
    simp only [hg, hga]; ring
  rw [hval] at h
  exact h
end Rev128SecondOrderBarrier
