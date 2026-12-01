import SingularPerturbation.Rev127D4Weighted

set_option autoImplicit false
open Set Filter
open scoped Topology intervalIntegral ContDiff
open DiplomPhysical
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularData

namespace Rev126ReviewPlanD4

variable {P : EquationData} {ε E : ℝ}

theorem dx_sub_on {S : Set (ℝ × ℝ)} {u v : Function2}
    (hu : ParabolicC21On u S) (hv : ParabolicC21On v S) {p : ℝ × ℝ} (hp : p ∈ S) :
    dx (fun x t => u x t - v x t) p.1 p.2 = dx u p.1 p.2 - dx v p.1 p.2 :=
  dx_sub (hu.has_dx p hp).differentiableAt (hv.has_dx p hp).differentiableAt

theorem dt_sub_on {S : Set (ℝ × ℝ)} {u v : Function2}
    (hu : ParabolicC21On u S) (hv : ParabolicC21On v S) {p : ℝ × ℝ} (hp : p ∈ S) :
    dt (fun x t => u x t - v x t) p.1 p.2 = dt u p.1 p.2 - dt v p.1 p.2 :=
  dt_sub (hu.has_dt p hp).differentiableAt (hv.has_dt p hp).differentiableAt

theorem dxx_sub_on {S : Set (ℝ × ℝ)} (hS : IsOpen S) {u v : Function2}
    (hu : ParabolicC21On u S) (hv : ParabolicC21On v S) {p : ℝ × ℝ} (hp : p ∈ S) :
    dxx (fun x t => u x t - v x t) p.1 p.2 = dxx u p.1 p.2 - dxx v p.1 p.2 := by
  have hev : (fun x => dx (fun x t => u x t - v x t) x p.2)
      =ᶠ[𝓝 p.1] ((fun x => dx u x p.2) - fun x => dx v x p.2) := by
    filter_upwards [mem_nhds_slice hS hp] with x hx
    exact dx_sub_on hu hv hx
  rw [show dxx (fun x t => u x t - v x t) p.1 p.2
      = deriv (fun x => dx (fun x t => u x t - v x t) x p.2) p.1 from rfl, hev.deriv_eq]
  exact deriv_sub (hu.has_dxx p hp).differentiableAt (hv.has_dxx p hp).differentiableAt

theorem stateMean_sub_aux {A : Coeff} {D : Set (ℝ × ℝ)}
    (hA : ContDiffOn ℝ 2 (full A) (box P.stateLo P.stateHi E D))
    {x t ul vl : ℝ} (hp : (x, t) ∈ D) (hε0 : 0 ≤ ε) (hεE : ε ≤ E)
    (hu : ul ∈ Icc P.stateLo P.stateHi) (hv : vl ∈ Icc P.stateLo P.stateHi) :
    A vl x t ε - A ul x t ε
      = (∫ s in (0 : ℝ)..1, derivWithin (fun z => A z x t ε) (Icc P.stateLo P.stateHi)
          (ul + s * (vl - ul))) * (vl - ul) := by
  by_cases hsame : ul = vl
  · rw [hsame, sub_self, sub_self, mul_zero]
  have hl : P.stateLo < P.stateHi := by
    rcases lt_or_gt_of_ne hsame with h | h
    · linarith [hu.1, hv.2]
    · linarith [hv.1, hu.2]
  have hΨ : ContDiff ℝ 2 (fun z : ℝ => ((z, (x, t)), ε)) :=
    (contDiff_id.prodMk contDiff_const).prodMk contDiff_const
  have hlincont : ContinuousOn (fun s : ℝ => ul + s * (vl - ul)) (Icc (0 : ℝ) 1) :=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
  have hlinmap : MapsTo (fun s : ℝ => ul + s * (vl - ul)) (Icc (0 : ℝ) 1)
      (Icc P.stateLo P.stateHi) := by
    intro s hs
    have h0 : (0 : ℝ) ≤ s := hs.1
    have h1 : s ≤ 1 := hs.2
    have hs1 : 0 ≤ 1 - s := by linarith
    have e : (1 - s) * ul + s * vl = ul + s * (vl - ul) := by ring
    show ul + s * (vl - ul) ∈ Icc P.stateLo P.stateHi
    rw [← e]
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hu.1 hs1, mul_le_mul_of_nonneg_left hv.1 h0],
      by nlinarith [mul_le_mul_of_nonneg_left hu.2 hs1, mul_le_mul_of_nonneg_left hv.2 h0]⟩
  have hPmap : MapsTo (fun z : ℝ => ((z, (x, t)), ε)) (Icc P.stateLo P.stateHi)
      (box P.stateLo P.stateHi E D) := fun z hz => ⟨⟨hz, hp⟩, hε0, hεE⟩
  have hg : ContDiffOn ℝ 2 (fun z => A z x t ε) (Icc P.stateLo P.stateHi) :=
    hA.comp hΨ.contDiffOn hPmap
  have hFcont : ContinuousOn (fun s : ℝ => A (ul + s * (vl - ul)) x t ε) (Icc (0 : ℝ) 1) :=
    hg.continuousOn.comp hlincont hlinmap
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => A (ul + s * (vl - ul)) x t ε)
        (derivWithin (fun z => A z x t ε) (Icc P.stateLo P.stateHi)
          (ul + s * (vl - ul)) * (vl - ul)) s := by
    intro s hs
    have hys : ul + s * (vl - ul) ∈ Ioo P.stateLo P.stateHi := by
      rcases lt_or_gt_of_ne hsame with h | h
      · have h1 : 0 < s * (vl - ul) := mul_pos hs.1 (by linarith)
        have h2 : s * (vl - ul) < vl - ul := by
          have : s * (vl - ul) < 1 * (vl - ul) :=
            mul_lt_mul_of_pos_right hs.2 (by linarith)
          linarith
        constructor <;> linarith [hu.1, hv.2]
      · have e : ul + s * (vl - ul) = vl + (1 - s) * (ul - vl) := by ring
        rw [e]
        have h1 : 0 < (1 - s) * (ul - vl) := mul_pos (by linarith [hs.2]) (by linarith)
        have h2 : (1 - s) * (ul - vl) < ul - vl := by
          have : (1 - s) * (ul - vl) < 1 * (ul - vl) :=
            mul_lt_mul_of_pos_right (by linarith [hs.1]) (by linarith)
          linarith
        constructor <;> linarith [hv.1, hu.2]
    have hpt : ((ul + s * (vl - ul), (x, t)), ε) ∈ box P.stateLo P.stateHi E D :=
      ⟨⟨⟨hys.1.le, hys.2.le⟩, hp⟩, hε0, hεE⟩
    have hmaps : MapsTo (fun z : ℝ => ((z, (x, t)), ε)) (Ioo P.stateLo P.stateHi)
        (box P.stateLo P.stateHi E D) :=
      fun z hz => ⟨⟨⟨hz.1.le, hz.2.le⟩, hp⟩, hε0, hεE⟩
    have hcomp := (hA.contDiffWithinAt (x := ((ul + s * (vl - ul), (x, t)), ε)) hpt).comp
      (ul + s * (vl - ul)) hΨ.contDiffWithinAt hmaps
    have hAt : ContDiffAt ℝ 2 (fun z => A z x t ε) (ul + s * (vl - ul)) :=
      hcomp.contDiffAt (Ioo_mem_nhds hys.1 hys.2)
    have hdiff : DifferentiableAt ℝ (fun z => A z x t ε) (ul + s * (vl - ul)) :=
      hAt.differentiableAt (by norm_num)
    have hYnhds : Icc P.stateLo P.stateHi ∈ 𝓝 (ul + s * (vl - ul)) :=
      Filter.mem_of_superset (Ioo_mem_nhds hys.1 hys.2)
        (fun z hz => (⟨hz.1.le, hz.2.le⟩ : z ∈ Icc P.stateLo P.stateHi))
    have hinner : HasDerivAt (fun z => A z x t ε)
        (derivWithin (fun z => A z x t ε) (Icc P.stateLo P.stateHi) (ul + s * (vl - ul)))
        (ul + s * (vl - ul)) := by
      rw [derivWithin_of_mem_nhds hYnhds]
      exact hdiff.hasDerivAt
    have hlinD : HasDerivAt (fun s : ℝ => ul + s * (vl - ul)) (vl - ul) s := by
      simpa using (((hasDerivAt_id s).mul_const (vl - ul)).const_add ul)
    exact hinner.comp s hlinD
  have hdcont : ContinuousOn (derivWithin (fun z => A z x t ε) (Icc P.stateLo P.stateHi))
      (Icc P.stateLo P.stateHi) :=
    hg.continuousOn_derivWithin (uniqueDiffOn_Icc hl) (by norm_num)
  have hdercont : ContinuousOn
      (fun s : ℝ => derivWithin (fun z => A z x t ε) (Icc P.stateLo P.stateHi)
        (ul + s * (vl - ul))) (Icc (0 : ℝ) 1) :=
    hdcont.comp hlincont hlinmap
  have hint : IntervalIntegrable
      (fun s : ℝ => derivWithin (fun z => A z x t ε) (Icc P.stateLo P.stateHi)
        (ul + s * (vl - ul)) * (vl - ul)) MeasureTheory.volume 0 1 := by
    have hc : ContinuousOn
        (fun s : ℝ => derivWithin (fun z => A z x t ε) (Icc P.stateLo P.stateHi)
          (ul + s * (vl - ul)) * (vl - ul)) (Icc (0 : ℝ) 1) :=
      hdercont.mul (continuousOn_const (c := vl - ul))
    have hc2 : ContinuousOn
        (fun s : ℝ => derivWithin (fun z => A z x t ε) (Icc P.stateLo P.stateHi)
          (ul + s * (vl - ul)) * (vl - ul)) (uIcc (0 : ℝ) 1) := by
      simpa [uIcc] using hc
    exact hc2.intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := (0 : ℝ)) (b := 1)
    zero_le_one hFcont hderiv hint
  rw [show ul + 1 * (vl - ul) = vl by ring,
    show ul + 0 * (vl - ul) = ul by ring] at hFTC
  rw [← intervalIntegral.integral_mul_const]
  exact hFTC.symm

theorem stateMean_sub {A : Coeff} {D : Set (ℝ × ℝ)} {u v : Function2}
    (hA : ContDiffOn ℝ 2 (full A) (box P.stateLo P.stateHi E D))
    {p : ℝ × ℝ} (hp : p ∈ D) (hε0 : 0 ≤ ε) (hεE : ε ≤ E)
    (hu : u p.1 p.2 ∈ Icc P.stateLo P.stateHi)
    (hv : v p.1 p.2 ∈ Icc P.stateLo P.stateHi) :
    A (v p.1 p.2) p.1 p.2 ε - A (u p.1 p.2) p.1 p.2 ε
      = stateMean P A ε u v p.1 p.2 * (v p.1 p.2 - u p.1 p.2) :=
  stateMean_sub_aux hA hp hε0 hεE hu hv

theorem physicalResidual_sub_left {A f : Coeff} {S : Set (ℝ × ℝ)}
    (hS : IsOpen S) {u v : Function2}
    (hu : ParabolicC21On u S) (hv : ParabolicC21On v S) {p : ℝ × ℝ} (hp : p ∈ S)
    (hA : A (v p.1 p.2) p.1 p.2 ε - A (u p.1 p.2) p.1 p.2 ε
        = stateMean P A ε u v p.1 p.2 * (v p.1 p.2 - u p.1 p.2))
    (hf : f (v p.1 p.2) p.1 p.2 ε - f (u p.1 p.2) p.1 p.2 ε
        = stateMean P f ε u v p.1 p.2 * (v p.1 p.2 - u p.1 p.2)) :
    physicalResidual A f ε v p.1 p.2 - physicalResidual A f ε u p.1 p.2
      = linearOp ε (drift A ε v)
          (fun x t => stateMean P A ε u v x t * dx u x t + stateMean P f ε u v x t)
          (fun x t => v x t - u x t) p.1 p.2 := by
  have hA' : A (v p.1 p.2) p.1 p.2 ε
      = A (u p.1 p.2) p.1 p.2 ε + stateMean P A ε u v p.1 p.2 * (v p.1 p.2 - u p.1 p.2) := by
    linarith
  have hf' : f (v p.1 p.2) p.1 p.2 ε
      = f (u p.1 p.2) p.1 p.2 ε + stateMean P f ε u v p.1 p.2 * (v p.1 p.2 - u p.1 p.2) := by
    linarith
  simp only [physicalResidual, linearOp, drift]
  rw [show dxx (fun x t => v x t - u x t) p.1 p.2 = dxx v p.1 p.2 - dxx u p.1 p.2 from
        dxx_sub_on hS hv hu hp,
      show dt (fun x t => v x t - u x t) p.1 p.2 = dt v p.1 p.2 - dt u p.1 p.2 from
        dt_sub_on hv hu hp,
      show dx (fun x t => v x t - u x t) p.1 p.2 = dx v p.1 p.2 - dx u p.1 p.2 from
        dx_sub_on hv hu hp]
  rw [hA', hf']
  ring

theorem physicalResidual_sub_right {A f : Coeff} {S : Set (ℝ × ℝ)}
    (hS : IsOpen S) {u v : Function2}
    (hu : ParabolicC21On u S) (hv : ParabolicC21On v S) {p : ℝ × ℝ} (hp : p ∈ S)
    (hA : A (v p.1 p.2) p.1 p.2 ε - A (u p.1 p.2) p.1 p.2 ε
        = stateMean P A ε u v p.1 p.2 * (v p.1 p.2 - u p.1 p.2))
    (hf : f (v p.1 p.2) p.1 p.2 ε - f (u p.1 p.2) p.1 p.2 ε
        = stateMean P f ε u v p.1 p.2 * (v p.1 p.2 - u p.1 p.2)) :
    physicalResidual A f ε v p.1 p.2 - physicalResidual A f ε u p.1 p.2
      = linearOp ε (drift A ε u)
          (fun x t => stateMean P A ε u v x t * dx v x t + stateMean P f ε u v x t)
          (fun x t => v x t - u x t) p.1 p.2 := by
  have hA' : A (v p.1 p.2) p.1 p.2 ε
      = A (u p.1 p.2) p.1 p.2 ε + stateMean P A ε u v p.1 p.2 * (v p.1 p.2 - u p.1 p.2) := by
    linarith
  have hf' : f (v p.1 p.2) p.1 p.2 ε
      = f (u p.1 p.2) p.1 p.2 ε + stateMean P f ε u v p.1 p.2 * (v p.1 p.2 - u p.1 p.2) := by
    linarith
  simp only [physicalResidual, linearOp, drift]
  rw [show dxx (fun x t => v x t - u x t) p.1 p.2 = dxx v p.1 p.2 - dxx u p.1 p.2 from
        dxx_sub_on hS hv hu hp,
      show dt (fun x t => v x t - u x t) p.1 p.2 = dt v p.1 p.2 - dt u p.1 p.2 from
        dt_sub_on hv hu hp,
      show dx (fun x t => v x t - u x t) p.1 p.2 = dx v p.1 p.2 - dx u p.1 p.2 from
        dx_sub_on hv hu hp]
  rw [hA', hf']
  ring

theorem uniqueDiff_left_slab (hgeom : PhysicalGeometry P) (hx : ContDiff ℝ 1 P.x0)
    {a b : ℝ} (hab : a < b) :
    UniqueDiffOn ℝ (leftClosed P.x0 ∩ {p : ℝ × ℝ | p.2 ∈ Icc a b}) := by
  let D := leftClosed P.x0 ∩ {p : ℝ × ℝ | p.2 ∈ Icc a b}
  let F := fun p : ℝ × ℝ => (DiplomPhysical.Pullback.coordinate (-1) P.x0 p.1 p.2, p.2)
  let G := fun p : ℝ × ℝ => ((p.1 - (-1)) / (P.x0 p.2 - (-1)), p.2)
  have hn : ∀ t, P.x0 t - (-1) ≠ 0 := fun t => by
    have h := (hgeom.interface_inside t).1; linarith
  have cF : ContDiff ℝ 1 F := by dsimp [F, DiplomPhysical.Pullback.coordinate]; fun_prop
  have cG : ContDiff ℝ 1 G :=
    ((contDiff_fst.sub contDiff_const).div ((hx.comp contDiff_snd).sub contDiff_const)
      (fun p => hn p.2)).prodMk contDiff_snd
  have df := cF.differentiable one_ne_zero
  have dg := cG.differentiable one_ne_zero
  have inv : F ∘ G = id := by
    funext p
    apply Prod.ext
    · show -1 + (p.1 - (-1)) / (P.x0 p.2 - (-1)) * (P.x0 p.2 - (-1)) = p.1
      rw [div_mul_cancel₀ _ (hn p.2)]
      ring
    · rfl
  intro p hp
  have hcomp := fderiv_comp p (df (G p)) (dg p)
  rw [inv, fderiv_id] at hcomp
  have onto : Function.Surjective (fderiv ℝ F (G p)) :=
    fun v => ⟨fderiv ℝ G p v, DFunLike.congr_fun hcomp.symm v⟩
  have hs : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ (Icc a b)) :=
    uniqueDiffOn_Icc_zero_one.prod (uniqueDiffOn_Icc hab)
  have hGp : G p ∈ Icc (0 : ℝ) 1 ×ˢ (Icc a b) := by
    have hL : (0 : ℝ) < P.x0 p.2 - (-1) := by
      have h := (hgeom.interface_inside p.2).1; linarith
    refine ⟨⟨?_, ?_⟩, hp.2⟩
    · exact div_nonneg (by linarith [hp.1.1]) hL.le
    · exact (div_le_one hL).mpr (by linarith [hp.1.2])
  have H := (df (G p)).hasFDerivAt.hasFDerivWithinAt.uniqueDiffWithinAt (hs (G p) hGp) onto.denseRange
  have e : F (G p) = p := congrFun inv p
  have hm : F '' (Icc (0 : ℝ) 1 ×ˢ (Icc a b)) ⊆ D := by
    rintro _ ⟨q, hq, rfl⟩
    have h1 := DiplomPhysical.Pullback.coordinate_left_closed P.x0 q.1 q.2
      (hgeom.interface_inside q.2).1 hq.1
    dsimp only [F, D]
    exact ⟨⟨h1.1, h1.2⟩, hq.2⟩
  exact e ▸ H.mono hm

theorem uniqueDiff_right_slab (hgeom : PhysicalGeometry P) (hx : ContDiff ℝ 1 P.x0)
    {a b : ℝ} (hab : a < b) :
    UniqueDiffOn ℝ (rightClosed P.x0 ∩ {p : ℝ × ℝ | p.2 ∈ Icc a b}) := by
  let D := rightClosed P.x0 ∩ {p : ℝ × ℝ | p.2 ∈ Icc a b}
  let F := fun p : ℝ × ℝ => (DiplomPhysical.Pullback.coordinate 1 P.x0 p.1 p.2, p.2)
  let G := fun p : ℝ × ℝ => ((p.1 - 1) / (P.x0 p.2 - 1), p.2)
  have hn : ∀ t, P.x0 t - 1 ≠ 0 := fun t => by
    have h := (hgeom.interface_inside t).2; linarith
  have cF : ContDiff ℝ 1 F := by dsimp [F, DiplomPhysical.Pullback.coordinate]; fun_prop
  have cG : ContDiff ℝ 1 G :=
    ((contDiff_fst.sub contDiff_const).div ((hx.comp contDiff_snd).sub contDiff_const)
      (fun p => hn p.2)).prodMk contDiff_snd
  have df := cF.differentiable one_ne_zero
  have dg := cG.differentiable one_ne_zero
  have inv : F ∘ G = id := by
    funext p
    apply Prod.ext
    · show 1 + (p.1 - 1) / (P.x0 p.2 - 1) * (P.x0 p.2 - 1) = p.1
      rw [div_mul_cancel₀ _ (hn p.2)]
      ring
    · rfl
  intro p hp
  have hcomp := fderiv_comp p (df (G p)) (dg p)
  rw [inv, fderiv_id] at hcomp
  have onto : Function.Surjective (fderiv ℝ F (G p)) :=
    fun v => ⟨fderiv ℝ G p v, DFunLike.congr_fun hcomp.symm v⟩
  have hs : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ (Icc a b)) :=
    uniqueDiffOn_Icc_zero_one.prod (uniqueDiffOn_Icc hab)
  have hGp : G p ∈ Icc (0 : ℝ) 1 ×ˢ (Icc a b) := by
    have hL : P.x0 p.2 - 1 < 0 := by
      have h := (hgeom.interface_inside p.2).2; linarith
    refine ⟨⟨?_, ?_⟩, hp.2⟩
    · exact div_nonneg_of_nonpos (by linarith [hp.1.2]) hL.le
    · exact (div_le_one_of_neg hL).mpr (by linarith [hp.1.1])
  have H := (df (G p)).hasFDerivAt.hasFDerivWithinAt.uniqueDiffWithinAt (hs (G p) hGp) onto.denseRange
  have e : F (G p) = p := congrFun inv p
  have hm : F '' (Icc (0 : ℝ) 1 ×ˢ (Icc a b)) ⊆ D := by
    rintro _ ⟨q, hq, rfl⟩
    have h1 := DiplomPhysical.Pullback.coordinate_right_closed P.x0 q.1 q.2
      (hgeom.interface_inside q.2).2 hq.1
    dsimp only [F, D]
    exact ⟨⟨h1.1, h1.2⟩, hq.2⟩
  exact e ▸ H.mono hm

theorem isClosed_leftClosed (hgeom : PhysicalGeometry P) : IsClosed (leftClosed P.x0) := by
  have h : leftClosed P.x0 = {p : ℝ × ℝ | -1 ≤ p.1} ∩ {p : ℝ × ℝ | p.1 ≤ P.x0 p.2} := by
    ext p; simp [leftClosed]
  rw [h]
  exact (isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_fst (hgeom.interface_continuous.comp continuous_snd))

theorem isClosed_rightClosed (hgeom : PhysicalGeometry P) : IsClosed (rightClosed P.x0) := by
  have h : rightClosed P.x0 = {p : ℝ × ℝ | P.x0 p.2 ≤ p.1} ∩ {p : ℝ × ℝ | p.1 ≤ 1} := by
    ext p; simp [rightClosed]
  rw [h]
  exact (isClosed_le (hgeom.interface_continuous.comp continuous_snd) continuous_fst).inter
    (isClosed_le continuous_fst continuous_const)

theorem isCompact_leftClosed_slab (hgeom : PhysicalGeometry P) {a b : ℝ} :
    IsCompact (leftClosed P.x0 ∩ {p : ℝ × ℝ | p.2 ∈ Icc a b}) := by
  refine IsCompact.of_isClosed_subset
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (isCompact_Icc (a := a) (b := b)))
    ((isClosed_leftClosed hgeom).inter (isClosed_Icc.preimage continuous_snd)) ?_
  rintro p ⟨⟨h1, h2⟩, h3, h4⟩
  have h5 := (hgeom.interface_inside p.2).2
  exact ⟨⟨by linarith, by linarith⟩, ⟨h3, h4⟩⟩

theorem isCompact_rightClosed_slab (hgeom : PhysicalGeometry P) {a b : ℝ} :
    IsCompact (rightClosed P.x0 ∩ {p : ℝ × ℝ | p.2 ∈ Icc a b}) := by
  refine IsCompact.of_isClosed_subset
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (isCompact_Icc (a := a) (b := b)))
    ((isClosed_rightClosed hgeom).inter (isClosed_Icc.preimage continuous_snd)) ?_
  rintro p ⟨⟨h1, h2⟩, h3, h4⟩
  have h5 := (hgeom.interface_inside p.2).1
  exact ⟨⟨by linarith, by linarith⟩, ⟨h3, h4⟩⟩

theorem derivWithin_eq_direction {A : Coeff} {D : Set (ℝ × ℝ)}
    (hAK : ContDiffOn ℝ 2 (full A) (box P.stateLo P.stateHi E D))
    (hst : P.stateLo < P.stateHi) {x t e : ℝ}
    (hK : ∀ z : ℝ, z ∈ Icc P.stateLo P.stateHi → ((z, (x, t)), e) ∈ box P.stateLo P.stateHi E D)
    {y : ℝ} (hy : y ∈ Icc P.stateLo P.stateHi) :
    derivWithin (fun z => A z x t e) (Icc P.stateLo P.stateHi) y
      = DiplomPhysical.Pullback.SideJets.direction (box P.stateLo P.stateHi E D) (full A)
          (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) ((y, (x, t)), e) := by
  have hz := hK y hy
  have hdiff : DifferentiableWithinAt ℝ (full A) (box P.stateLo P.stateHi E D) ((y, (x, t)), e) :=
    hAK.differentiableOn (by norm_num) _ hz
  have H := hdiff.hasFDerivWithinAt
  have du : HasDerivAt (fun z : ℝ => ((z, (x, t)), e)) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) y :=
    ((hasDerivAt_id y).prodMk (hasDerivAt_const y (x, t))).prodMk (hasDerivAt_const y e)
  have U := H.comp_hasDerivWithinAt_of_eq (l := full A) y du.hasDerivWithinAt
    (fun z hz' => hK z hz') rfl
  have hder := U.derivWithin ((uniqueDiffOn_Icc hst) y hy)
  exact hder

theorem side_deriv_bound {A : Coeff} {D : Set (ℝ × ℝ)}
    (hE : 0 < E) (hst : P.stateLo < P.stateHi)
    (hDuniq : UniqueDiffOn ℝ D) (hDcompact : IsCompact D)
    (hA : ContDiffOn ℝ 2 (full A) (box P.stateLo P.stateHi E D)) :
    ∃ C ≥ 0, ∀ (x t e y : ℝ), (x, t) ∈ D → 0 ≤ e → e ≤ E →
      y ∈ Icc P.stateLo P.stateHi →
      |derivWithin (fun z => A z x t e) (Icc P.stateLo P.stateHi) y| ≤ C := by
  let K := box P.stateLo P.stateHi E D
  have hKuniq : UniqueDiffOn ℝ K :=
    ((uniqueDiffOn_Icc hst).prod hDuniq).prod (uniqueDiffOn_Icc hE)
  have hKcompact : IsCompact K := (isCompact_Icc.prod hDcompact).prod (isCompact_Icc (a := (0:ℝ)) (b := E))
  have hdir : ContDiffOn ℝ 0 (DiplomPhysical.Pullback.SideJets.direction K (full A)
      (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ))) K :=
    DiplomPhysical.Pullback.SideJets.direction_smooth (n := 0) hKuniq
      (hA.of_le (by norm_num)) _
  obtain ⟨C, hC⟩ := hKcompact.exists_bound_of_continuousOn hdir.continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x t e y hxD he0 heE hy
  rw [derivWithin_eq_direction (E := E) (D := D) (A := A) hA hst
    (fun z hz => ⟨⟨hz, hxD⟩, he0, heE⟩) hy]
  have h := hC ((y, (x, t)), e) ⟨⟨hy, hxD⟩, he0, heE⟩
  have h2 : |DiplomPhysical.Pullback.SideJets.direction K (full A)
      (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) ((y, (x, t)), e)| ≤ C := by
    simpa [Real.norm_eq_abs] using h
  exact le_trans h2 (le_max_left _ _)

theorem side_coeff_bound {A : Coeff} {D : Set (ℝ × ℝ)}
    (hDcompact : IsCompact D)
    (hA : ContDiffOn ℝ 2 (full A) (box P.stateLo P.stateHi E D)) :
    ∃ C ≥ 0, ∀ (x t e y : ℝ), (x, t) ∈ D → 0 ≤ e → e ≤ E →
      y ∈ Icc P.stateLo P.stateHi → |A y x t e| ≤ C := by
  let K := box P.stateLo P.stateHi E D
  have hKcompact : IsCompact K := (isCompact_Icc.prod hDcompact).prod (isCompact_Icc (a := (0:ℝ)) (b := E))
  obtain ⟨C, hC⟩ := hKcompact.exists_bound_of_continuousOn hA.continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x t e y hxD he0 heE hy
  have h := hC ((y, (x, t)), e) ⟨⟨hy, hxD⟩, he0, heE⟩
  have h2 : |A y x t e| ≤ C := by
    simpa [full, Real.norm_eq_abs] using h
  exact le_trans h2 (le_max_left _ _)

theorem stateMean_abs_le {A : Coeff} {C : ℝ} {D : Set (ℝ × ℝ)}
    (hC : ∀ (x t e y : ℝ), (x, t) ∈ D → 0 ≤ e → e ≤ E →
      y ∈ Icc P.stateLo P.stateHi →
      |derivWithin (fun z => A z x t e) (Icc P.stateLo P.stateHi) y| ≤ C)
    {x t : ℝ} (hx : (x, t) ∈ D)
    (he0 : 0 ≤ ε) (heE : ε ≤ E)
    {lo hi : Function2} (hlo : lo x t ∈ Icc P.stateLo P.stateHi)
    (hhi : hi x t ∈ Icc P.stateLo P.stateHi) :
    |stateMean P A ε lo hi x t| ≤ C := by
  have hbnd : ∀ s ∈ uIoc (0 : ℝ) 1,
      ‖derivWithin (fun z => A z x t ε) (Icc P.stateLo P.stateHi)
        (lo x t + s * (hi x t - lo x t))‖ ≤ C := by
    intro s hs
    have hs' : s ∈ Ioc (0 : ℝ) 1 := by simpa [uIoc] using hs
    have hs0 : (0 : ℝ) ≤ s := le_of_lt hs'.1
    have hs1 : s ≤ 1 := hs'.2
    have hmem : lo x t + s * (hi x t - lo x t) ∈ Icc P.stateLo P.stateHi := by
      have hs1' : 0 ≤ 1 - s := by linarith
      have e : (1 - s) * lo x t + s * (hi x t) = lo x t + s * (hi x t - lo x t) := by ring
      rw [← e]
      exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hlo.1 hs1',
          mul_le_mul_of_nonneg_left hhi.1 hs0],
        by nlinarith [mul_le_mul_of_nonneg_left hlo.2 hs1',
          mul_le_mul_of_nonneg_left hhi.2 hs0]⟩
    rw [Real.norm_eq_abs]
    exact hC x t ε _ hx he0 heE hmem
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hbnd
  have h' : |stateMean P A ε lo hi x t| ≤ C * |1 - (0 : ℝ)| := by
    simpa [stateMean, Real.norm_eq_abs] using h
  simpa using h'

theorem horizon_coeff_bounds {A f : Coeff} {D Sopen : Set (ℝ × ℝ)}
    {bref ref lo hi : Function2} (hE : 0 < E) (hε : 0 < ε) (hεE : ε ≤ E)
    (hst : P.stateLo < P.stateHi)
    (hDuniq : UniqueDiffOn ℝ D) (hDcompact : IsCompact D)
    (hA : ContDiffOn ℝ 2 (full A) (box P.stateLo P.stateHi E D))
    (hf : ContDiffOn ℝ 2 (full f) (box P.stateLo P.stateHi E D))
    {τ S : ℝ} (hτS : τ < S)
    (hside : ∀ p : ℝ × ℝ, p ∈ Sopen → τ < p.2 → p.2 ≤ S → p ∈ D)
    (hSopen : Sopen ⊆ leftOpen P.x0 ∪ rightOpen P.x0)
    (hRlo : StateRangeOn P lo (futureClosed τ)) (hRhi : StateRangeOn P hi (futureClosed τ))
    (hRb : StateRangeOn P bref (futureClosed τ))
    (href : FiniteHorizonGradientBound P τ ref) :
    ∃ M ≥ 0, ∀ p ∈ Sopen ∩ futureOpen τ, p.2 ≤ S →
      |drift A ε bref p.1 p.2| ≤ M ∧
      -M ≤ (stateMean P A ε lo hi p.1 p.2 * dx ref p.1 p.2 + stateMean P f ε lo hi p.1 p.2) := by
  obtain ⟨CA, hCAnn, hCA⟩ := side_coeff_bound (A := A) (D := D) hDcompact hA
  obtain ⟨CB, hCBnn, hCB⟩ := side_deriv_bound (A := A) (E := E) (D := D) hE hst hDuniq hDcompact hA
  obtain ⟨CC, hCCnn, hCC⟩ := side_deriv_bound (A := f) (E := E) (D := D) hE hst hDuniq hDcompact hf
  obtain ⟨Kref, hKrefnn, hKref⟩ := href S hτS
  have hMnn : 0 ≤ max CA (CB * Kref + CC) :=
    le_trans hCAnn (le_max_left _ _)
  refine ⟨max CA (CB * Kref + CC), hMnn, ?_⟩
  intro p hp hpS
  have hpd : p ∈ D := hside p hp.1 hp.2.2 hpS
  have hpc : p ∈ futureClosed τ := ⟨⟨hp.2.1.1.le, hp.2.1.2.le⟩, le_of_lt hp.2.2⟩
  have hlo := hRlo p hpc
  have hhi := hRhi p hpc
  have hb := hRb p hpc
  have he0 : (0 : ℝ) ≤ ε := hε.le
  have h1 : |drift A ε bref p.1 p.2| ≤ CA := by
    have h := hCA p.1 p.2 ε (bref p.1 p.2) hpd he0 hεE hb
    simpa [drift] using h
  have h2 : |stateMean P A ε lo hi p.1 p.2| ≤ CB := stateMean_abs_le hCB hpd he0 hεE hlo hhi
  have h3 : |stateMean P f ε lo hi p.1 p.2| ≤ CC := stateMean_abs_le hCC hpd he0 hεE hlo hhi
  have h4 : |dx ref p.1 p.2| ≤ Kref := hKref p ⟨hSopen hp.1, hp.2⟩ hpS
  refine ⟨le_trans h1 (le_max_left _ _), ?_⟩
  have h6 : |stateMean P A ε lo hi p.1 p.2 * dx ref p.1 p.2| ≤ CB * Kref := by
    rw [abs_mul]
    exact mul_le_mul h2 h4 (abs_nonneg _) hCBnn
  have h5 : |stateMean P A ε lo hi p.1 p.2 * dx ref p.1 p.2
      + stateMean P f ε lo hi p.1 p.2| ≤ CB * Kref + CC := by
    calc |stateMean P A ε lo hi p.1 p.2 * dx ref p.1 p.2
          + stateMean P f ε lo hi p.1 p.2|
        ≤ |stateMean P A ε lo hi p.1 p.2 * dx ref p.1 p.2|
            + |stateMean P f ε lo hi p.1 p.2| := abs_add_le _ _
      _ ≤ CB * Kref + CC := by linarith
  have hle := (abs_le.mp h5).1
  have hneg : -max CA (CB * Kref + CC) ≤ -(CB * Kref + CC) :=
    neg_le_neg (le_max_right _ _)
  linarith

theorem ib_nonlinear_weak_proof : ∀ (P : EquationData) (φm φp : Function2)
    (p₀ : ℝ → ℝ) (E ε τ : ℝ) (lo hi : Function2),
    Inputs P φm φp p₀ E → 0 < ε → ε ≤ E →
    IBClass P τ lo → IBClass P τ hi →
    StateRangeOn P lo (futureClosed τ) → StateRangeOn P hi (futureClosed τ) →
    (FiniteHorizonGradientBound P τ lo ∨ FiniteHorizonGradientBound P τ hi) →
    NegativeJumpOn P (fun x t => hi x t - lo x t) (Ioi τ) →
    (∀ x ∈ Icc (-1 : ℝ) 1, lo x τ ≤ hi x τ) →
    (∀ t : ℝ, τ ≤ t → lo (-1) t ≤ hi (-1) t ∧ lo 1 t ≤ hi 1 t) →
    (∀ p ∈ leftOpen P.x0 ∩ futureOpen τ,
      physicalResidual P.Am P.fm ε hi p.1 p.2 ≤ physicalResidual P.Am P.fm ε lo p.1 p.2) →
    (∀ p ∈ rightOpen P.x0 ∩ futureOpen τ,
      physicalResidual P.Ap P.fp ε hi p.1 p.2 ≤ physicalResidual P.Ap P.fp ε lo p.1 p.2) →
    ∀ p ∈ futureClosed τ, lo p.1 p.2 ≤ hi p.1 p.2 := by
  intro P φm φp p₀ E ε τ lo hi hinp hε hεE hClo hChi hRlo hRhi hgrad hjump hinit hbdy hresm hresp
  have hgeom : PhysicalGeometry P := hinp.h.geometry
  have hEpos : 0 < E := hinp.hE
  have hx1 : ContDiff ℝ 1 P.x0 := hinp.hx.of_le (by norm_num)
  have hopenL : IsOpen (leftOpen P.x0 ∩ futureOpen τ) :=
    (isOpen_leftOpen hgeom.interface_continuous).inter (isOpen_futureOpen τ)
  have hopenR : IsOpen (rightOpen P.x0 ∩ futureOpen τ) :=
    (isOpen_rightOpen hgeom.interface_continuous).inter (isOpen_futureOpen τ)
  rcases lt_or_eq_of_le hgeom.state_order with hst | hst
  · have hcls : IBClass P τ (fun x t => hi x t - lo x t) :=
      ibClass_sub hgeom.interface_continuous hChi hClo
    have hinit' : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ (fun x t => hi x t - lo x t) x τ := by
      intro x hx
      have := hinit x hx
      show 0 ≤ hi x τ - lo x τ
      linarith
    have hbdy' : ∀ t : ℝ, τ ≤ t → 0 ≤ (fun x t => hi x t - lo x t) (-1) t ∧
        0 ≤ (fun x t => hi x t - lo x t) 1 t := by
      intro t ht
      obtain ⟨h1, h2⟩ := hbdy t ht
      exact ⟨by show (0 : ℝ) ≤ hi (-1) t - lo (-1) t; linarith,
        by show (0 : ℝ) ≤ hi 1 t - lo 1 t; linarith⟩
    rcases hgrad with hglo | hghi
    ·
      have hFin : FiniteHorizonBounds P τ (drift P.Am ε hi) (drift P.Ap ε hi)
          (fun x t => stateMean P P.Am ε lo hi x t * dx lo x t + stateMean P P.fm ε lo hi x t) (fun x t => stateMean P P.Ap ε lo hi x t * dx lo x t + stateMean P P.fp ε lo hi x t) := by
        intro S hτS
        have hsideL : ∀ p : ℝ × ℝ, p ∈ leftOpen P.x0 → τ < p.2 → p.2 ≤ S →
            p ∈ leftClosed P.x0 ∩ {q : ℝ × ℝ | q.2 ∈ Icc τ S} :=
          fun p hp hτp hpS => ⟨⟨hp.1.le, hp.2.le⟩, ⟨le_of_lt hτp, hpS⟩⟩
        have hsideR : ∀ p : ℝ × ℝ, p ∈ rightOpen P.x0 → τ < p.2 → p.2 ≤ S →
            p ∈ rightClosed P.x0 ∩ {q : ℝ × ℝ | q.2 ∈ Icc τ S} :=
          fun p hp hτp hpS => ⟨⟨hp.1.le, hp.2.le⟩, ⟨le_of_lt hτp, hpS⟩⟩
        obtain ⟨ML, hMLnn, hML⟩ := horizon_coeff_bounds (E := E) (ε := ε)
          (A := P.Am) (f := P.fm) (D := leftClosed P.x0 ∩ {q : ℝ × ℝ | q.2 ∈ Icc τ S})
          (Sopen := leftOpen P.x0) (bref := hi) (ref := lo)
          hEpos hε hεE hst (uniqueDiff_left_slab hgeom hx1 hτS)
          (isCompact_leftClosed_slab hgeom)
          (hinp.hAm.mono (by rintro ⟨⟨y, q⟩, e⟩ ⟨⟨hy, hq, hqs⟩, he⟩; exact ⟨⟨hy, hq⟩, he⟩))
          (hinp.hfm.mono (by rintro ⟨⟨y, q⟩, e⟩ ⟨⟨hy, hq, hqs⟩, he⟩; exact ⟨⟨hy, hq⟩, he⟩))
          hτS hsideL
          (fun p hp => Or.inl hp) hRlo hRhi hRhi hglo
        obtain ⟨MR, hMRnn, hMR⟩ := horizon_coeff_bounds (E := E) (ε := ε)
          (A := P.Ap) (f := P.fp) (D := rightClosed P.x0 ∩ {q : ℝ × ℝ | q.2 ∈ Icc τ S})
          (Sopen := rightOpen P.x0) (bref := hi) (ref := lo)
          hEpos hε hεE hst (uniqueDiff_right_slab hgeom hx1 hτS)
          (isCompact_rightClosed_slab hgeom)
          (hinp.hAp.mono (by rintro ⟨⟨y, q⟩, e⟩ ⟨⟨hy, hq, hqs⟩, he⟩; exact ⟨⟨hy, hq⟩, he⟩))
          (hinp.hfp.mono (by rintro ⟨⟨y, q⟩, e⟩ ⟨⟨hy, hq, hqs⟩, he⟩; exact ⟨⟨hy, hq⟩, he⟩))
          hτS hsideR
          (fun p hp => Or.inr hp) hRlo hRhi hRhi hglo
        refine ⟨max ML MR, le_trans hMLnn (le_max_left _ _), ?_, ?_⟩
        · intro p hp hpS
          obtain ⟨h1, h2⟩ := hML p hp hpS
          exact ⟨le_trans h1 (le_max_left _ _),
            le_trans (neg_le_neg (le_max_left ML MR)) h2⟩
        · intro p hp hpS
          obtain ⟨h1, h2⟩ := hMR p hp hpS
          exact ⟨le_trans h1 (le_max_right _ _),
            le_trans (neg_le_neg (le_max_right ML MR)) h2⟩
      have hLm : ∀ p ∈ leftOpen P.x0 ∩ futureOpen τ,
          linearOp ε (drift P.Am ε hi) (fun x t => stateMean P P.Am ε lo hi x t * dx lo x t + stateMean P P.fm ε lo hi x t)
            (fun x t => hi x t - lo x t) p.1 p.2 ≤ 0 := by
        intro p hp
        have hpc : p ∈ futureClosed τ := leftOpen_subset_futureClosed τ hp
        have hsub := physicalResidual_sub_left (A := P.Am) (f := P.fm) (S := leftOpen P.x0 ∩ futureOpen τ)
          hopenL hClo.parabolic_m hChi.parabolic_m hp
          (stateMean_sub hinp.hAm ⟨hp.1.1.le, hp.1.2.le⟩ (le_of_lt hε) hεE (hRlo p hpc) (hRhi p hpc))
          (stateMean_sub hinp.hfm ⟨hp.1.1.le, hp.1.2.le⟩ (le_of_lt hε) hεE (hRlo p hpc) (hRhi p hpc))
        have hres := hresm p hp
        have : linearOp ε (drift P.Am ε hi)
            (fun x t => stateMean P P.Am ε lo hi x t * dx lo x t
              + stateMean P P.fm ε lo hi x t) (fun x t => hi x t - lo x t) p.1 p.2 ≤ 0 := by
          linarith [hsub]
        exact this
      have hRm : ∀ p ∈ rightOpen P.x0 ∩ futureOpen τ,
          linearOp ε (drift P.Ap ε hi) (fun x t => stateMean P P.Ap ε lo hi x t * dx lo x t + stateMean P P.fp ε lo hi x t)
            (fun x t => hi x t - lo x t) p.1 p.2 ≤ 0 := by
        intro p hp
        have hpc : p ∈ futureClosed τ := rightOpen_subset_futureClosed τ hp
        have hsub := physicalResidual_sub_left (A := P.Ap) (f := P.fp) (S := rightOpen P.x0 ∩ futureOpen τ)
          hopenR hClo.parabolic_p hChi.parabolic_p hp
          (stateMean_sub hinp.hAp ⟨hp.1.1.le, hp.1.2.le⟩ (le_of_lt hε) hεE (hRlo p hpc) (hRhi p hpc))
          (stateMean_sub hinp.hfp ⟨hp.1.1.le, hp.1.2.le⟩ (le_of_lt hε) hεE (hRlo p hpc) (hRhi p hpc))
        have hres := hresp p hp
        have : linearOp ε (drift P.Ap ε hi)
            (fun x t => stateMean P P.Ap ε lo hi x t * dx lo x t
              + stateMean P P.fp ε lo hi x t) (fun x t => hi x t - lo x t) p.1 p.2 ≤ 0 := by
          linarith [hsub]
        exact this
      intro p hp
      have hres := ib_weak_proof P ε τ (drift P.Am ε hi) (drift P.Ap ε hi)
        (fun x t => stateMean P P.Am ε lo hi x t * dx lo x t + stateMean P P.fm ε lo hi x t) (fun x t => stateMean P P.Ap ε lo hi x t * dx lo x t + stateMean P P.fp ε lo hi x t)
        (fun x t => hi x t - lo x t) hgeom hx1 hε hcls hFin hjump hinit' hbdy' hLm hRm p hp
      linarith
    ·
      have hFin : FiniteHorizonBounds P τ (drift P.Am ε lo) (drift P.Ap ε lo)
          (fun x t => stateMean P P.Am ε lo hi x t * dx hi x t + stateMean P P.fm ε lo hi x t) (fun x t => stateMean P P.Ap ε lo hi x t * dx hi x t + stateMean P P.fp ε lo hi x t) := by
        intro S hτS
        have hsideL : ∀ p : ℝ × ℝ, p ∈ leftOpen P.x0 → τ < p.2 → p.2 ≤ S →
            p ∈ leftClosed P.x0 ∩ {q : ℝ × ℝ | q.2 ∈ Icc τ S} :=
          fun p hp hτp hpS => ⟨⟨hp.1.le, hp.2.le⟩, ⟨le_of_lt hτp, hpS⟩⟩
        have hsideR : ∀ p : ℝ × ℝ, p ∈ rightOpen P.x0 → τ < p.2 → p.2 ≤ S →
            p ∈ rightClosed P.x0 ∩ {q : ℝ × ℝ | q.2 ∈ Icc τ S} :=
          fun p hp hτp hpS => ⟨⟨hp.1.le, hp.2.le⟩, ⟨le_of_lt hτp, hpS⟩⟩
        obtain ⟨ML, hMLnn, hML⟩ := horizon_coeff_bounds (E := E) (ε := ε)
          (A := P.Am) (f := P.fm) (D := leftClosed P.x0 ∩ {q : ℝ × ℝ | q.2 ∈ Icc τ S})
          (Sopen := leftOpen P.x0) (bref := lo) (ref := hi)
          hEpos hε hεE hst (uniqueDiff_left_slab hgeom hx1 hτS)
          (isCompact_leftClosed_slab hgeom)
          (hinp.hAm.mono (by rintro ⟨⟨y, q⟩, e⟩ ⟨⟨hy, hq, hqs⟩, he⟩; exact ⟨⟨hy, hq⟩, he⟩))
          (hinp.hfm.mono (by rintro ⟨⟨y, q⟩, e⟩ ⟨⟨hy, hq, hqs⟩, he⟩; exact ⟨⟨hy, hq⟩, he⟩))
          hτS hsideL
          (fun p hp => Or.inl hp) hRlo hRhi hRlo hghi
        obtain ⟨MR, hMRnn, hMR⟩ := horizon_coeff_bounds (E := E) (ε := ε)
          (A := P.Ap) (f := P.fp) (D := rightClosed P.x0 ∩ {q : ℝ × ℝ | q.2 ∈ Icc τ S})
          (Sopen := rightOpen P.x0) (bref := lo) (ref := hi)
          hEpos hε hεE hst (uniqueDiff_right_slab hgeom hx1 hτS)
          (isCompact_rightClosed_slab hgeom)
          (hinp.hAp.mono (by rintro ⟨⟨y, q⟩, e⟩ ⟨⟨hy, hq, hqs⟩, he⟩; exact ⟨⟨hy, hq⟩, he⟩))
          (hinp.hfp.mono (by rintro ⟨⟨y, q⟩, e⟩ ⟨⟨hy, hq, hqs⟩, he⟩; exact ⟨⟨hy, hq⟩, he⟩))
          hτS hsideR
          (fun p hp => Or.inr hp) hRlo hRhi hRlo hghi
        refine ⟨max ML MR, le_trans hMLnn (le_max_left _ _), ?_, ?_⟩
        · intro p hp hpS
          obtain ⟨h1, h2⟩ := hML p hp hpS
          exact ⟨le_trans h1 (le_max_left _ _),
            le_trans (neg_le_neg (le_max_left ML MR)) h2⟩
        · intro p hp hpS
          obtain ⟨h1, h2⟩ := hMR p hp hpS
          exact ⟨le_trans h1 (le_max_right _ _),
            le_trans (neg_le_neg (le_max_right ML MR)) h2⟩
      have hLm : ∀ p ∈ leftOpen P.x0 ∩ futureOpen τ,
          linearOp ε (drift P.Am ε lo) (fun x t => stateMean P P.Am ε lo hi x t * dx hi x t + stateMean P P.fm ε lo hi x t)
            (fun x t => hi x t - lo x t) p.1 p.2 ≤ 0 := by
        intro p hp
        have hpc : p ∈ futureClosed τ := leftOpen_subset_futureClosed τ hp
        have hsub := physicalResidual_sub_right (A := P.Am) (f := P.fm) (S := leftOpen P.x0 ∩ futureOpen τ)
          hopenL hClo.parabolic_m hChi.parabolic_m hp
          (stateMean_sub hinp.hAm ⟨hp.1.1.le, hp.1.2.le⟩ (le_of_lt hε) hεE (hRlo p hpc) (hRhi p hpc))
          (stateMean_sub hinp.hfm ⟨hp.1.1.le, hp.1.2.le⟩ (le_of_lt hε) hεE (hRlo p hpc) (hRhi p hpc))
        have hres := hresm p hp
        have : linearOp ε (drift P.Am ε lo)
            (fun x t => stateMean P P.Am ε lo hi x t * dx hi x t
              + stateMean P P.fm ε lo hi x t) (fun x t => hi x t - lo x t) p.1 p.2 ≤ 0 := by
          linarith [hsub]
        exact this
      have hRm : ∀ p ∈ rightOpen P.x0 ∩ futureOpen τ,
          linearOp ε (drift P.Ap ε lo) (fun x t => stateMean P P.Ap ε lo hi x t * dx hi x t + stateMean P P.fp ε lo hi x t)
            (fun x t => hi x t - lo x t) p.1 p.2 ≤ 0 := by
        intro p hp
        have hpc : p ∈ futureClosed τ := rightOpen_subset_futureClosed τ hp
        have hsub := physicalResidual_sub_right (A := P.Ap) (f := P.fp) (S := rightOpen P.x0 ∩ futureOpen τ)
          hopenR hClo.parabolic_p hChi.parabolic_p hp
          (stateMean_sub hinp.hAp ⟨hp.1.1.le, hp.1.2.le⟩ (le_of_lt hε) hεE (hRlo p hpc) (hRhi p hpc))
          (stateMean_sub hinp.hfp ⟨hp.1.1.le, hp.1.2.le⟩ (le_of_lt hε) hεE (hRlo p hpc) (hRhi p hpc))
        have hres := hresp p hp
        have : linearOp ε (drift P.Ap ε lo)
            (fun x t => stateMean P P.Ap ε lo hi x t * dx hi x t
              + stateMean P P.fp ε lo hi x t) (fun x t => hi x t - lo x t) p.1 p.2 ≤ 0 := by
          linarith [hsub]
        exact this
      intro p hp
      have hres := ib_weak_proof P ε τ (drift P.Am ε lo) (drift P.Ap ε lo)
        (fun x t => stateMean P P.Am ε lo hi x t * dx hi x t + stateMean P P.fm ε lo hi x t) (fun x t => stateMean P P.Ap ε lo hi x t * dx hi x t + stateMean P P.fp ε lo hi x t)
        (fun x t => hi x t - lo x t) hgeom hx1 hε hcls hFin hjump hinit' hbdy' hLm hRm p hp
      linarith
  · intro p hp
    have h1 := hRlo p hp
    have h2 := hRhi p hp
    rw [hst] at h1 h2
    simp only [mem_Icc] at h1 h2
    linarith [h1.1, h2.2]

end Rev126ReviewPlanD4
