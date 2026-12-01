import SingularPerturbation.NextBlockTarget_D4

set_option autoImplicit false
open Set Filter
open scoped Topology intervalIntegral ContDiff
open DiplomPhysical
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularData

namespace Rev126ReviewPlanD4

theorem futureClosed_slab_eq (τ S : ℝ) :
    futureClosed τ ∩ {p : ℝ × ℝ | p.2 ≤ S} = Icc (-1 : ℝ) 1 ×ˢ Icc τ S := by
  ext p
  simp only [futureClosed, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_Icc]
  tauto

theorem isCompact_futureClosed_slab (τ S : ℝ) :
    IsCompact (futureClosed τ ∩ {p : ℝ × ℝ | p.2 ≤ S}) := by
  rw [futureClosed_slab_eq]
  exact isCompact_Icc.prod isCompact_Icc

theorem nonempty_futureClosed_slab {τ S : ℝ} (h : τ ≤ S) :
    (futureClosed τ ∩ {p : ℝ × ℝ | p.2 ≤ S}).Nonempty := by
  rw [futureClosed_slab_eq]
  exact ⟨(0, τ), by simp [h]⟩

theorem exists_isMinOn_slab {w : Function2} {τ S : ℝ}
    (hw : ContinuousOn (Function.uncurry w) (futureClosed τ)) (hτS : τ ≤ S) :
    ∃ p ∈ futureClosed τ ∩ {q : ℝ × ℝ | q.2 ≤ S},
      IsMinOn (Function.uncurry w) (futureClosed τ ∩ {q : ℝ × ℝ | q.2 ≤ S}) p := by
  have hcont : ContinuousOn (Function.uncurry w) (futureClosed τ ∩ {q : ℝ × ℝ | q.2 ≤ S}) :=
    hw.mono inter_subset_left
  exact (isCompact_futureClosed_slab τ S).exists_isMinOn
    (nonempty_futureClosed_slab hτS) hcont

theorem derivWithin_Iio_nonpos_of_le {g : ℝ → ℝ} {x L ρ : ℝ}
    (hρ : 0 < ρ) (hg : HasDerivWithinAt g L (Iio x) x)
    (hmin : ∀ y, x - ρ < y → y < x → g x ≤ g y) : L ≤ 0 := by
  have hslope : Tendsto (slope g x) (𝓝[Iio x] x) (𝓝 L) :=
    (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hg
  refine isClosed_Iic.mem_of_tendsto hslope ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (Ioo_mem_nhds (by linarith : x - ρ < x) (by linarith : x < x + 1)),
    self_mem_nhdsWithin] with y hy hyx
  have hyx' : y - x < 0 := sub_neg.mpr hyx
  have hge : 0 ≤ g y - g x := by linarith [hmin y hy.1 hyx]
  simpa [slope_fun_def_field, div_eq_inv_mul] using
    mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hyx'.le) hge

theorem derivWithin_Ioi_nonneg_of_le {g : ℝ → ℝ} {x L ρ : ℝ}
    (hρ : 0 < ρ) (hg : HasDerivWithinAt g L (Ioi x) x)
    (hmin : ∀ y, x < y → y < x + ρ → g x ≤ g y) : 0 ≤ L := by
  have hslope : Tendsto (slope g x) (𝓝[Ioi x] x) (𝓝 L) :=
    (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hg
  refine isClosed_Ici.mem_of_tendsto hslope ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (Ioo_mem_nhds (by linarith : x - 1 < x) (by linarith : x < x + ρ)),
    self_mem_nhdsWithin] with y hy hyx
  have hyx' : 0 < y - x := sub_pos.mpr hyx
  have hge : 0 ≤ g y - g x := by linarith [hmin y hyx hy.2]
  simpa [slope_fun_def_field, div_eq_inv_mul] using mul_nonneg (inv_nonneg.mpr hyx'.le) hge

theorem section_deriv_eq_zero_of_le {w : Function2} {p : ℝ × ℝ} {ρ : ℝ}
    (hρ : 0 < ρ)
    (hmin : ∀ q : ℝ × ℝ, |q.1 - p.1| < ρ → |q.2 - p.2| < ρ → w p.1 p.2 ≤ w q.1 q.2) :
    (∀ x, HasDerivAt (fun y => w y p.2) x p.1 → x = 0) ∧
      (∀ t, HasDerivAt (fun s => w p.1 s) t p.2 → t = 0) := by
  have hnb1 : Metric.ball p.1 ρ ∈ 𝓝 p.1 :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ)
  have hnb2 : Metric.ball p.2 ρ ∈ 𝓝 p.2 :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ)
  constructor
  · intro x hx
    refine IsLocalMin.hasDerivAt_eq_zero ?_ hx
    exact Filter.eventually_of_mem hnb1 (fun y hy => by
      have : |y - p.1| < ρ := by
        simpa [Real.dist_eq] using hy
      exact hmin (y, p.2) this (by simpa using hρ))
  · intro t ht
    refine IsLocalMin.hasDerivAt_eq_zero ?_ ht
    exact Filter.eventually_of_mem hnb2 (fun s hs => by
      have : |s - p.2| < ρ := by
        simpa [Real.dist_eq] using hs
      exact hmin (p.1, s) (by simpa using hρ) this)

theorem dx_sub {u v : Function2} {x t : ℝ}
    (hu : DifferentiableAt ℝ (fun y => u y t) x) (hv : DifferentiableAt ℝ (fun y => v y t) x) :
    dx (fun x t => u x t - v x t) x t = dx u x t - dx v x t := by
  simp only [dx]
  exact deriv_sub hu hv

theorem dxx_sub {u v : Function2} {x t : ℝ}
    (hu : ∀ y, HasDerivAt (fun z => u z t) (dx u y t) y)
    (hv : ∀ y, HasDerivAt (fun z => v z t) (dx v y t) y)
    (hu2 : HasDerivAt (fun y => dx u y t) (dxx u x t) x)
    (hv2 : HasDerivAt (fun y => dx v y t) (dxx v x t) x) :
    dxx (fun x t => u x t - v x t) x t = dxx u x t - dxx v x t := by
  simp only [dxx]
  have hfun : (fun y => dx (fun x t => u x t - v x t) y t)
      = (fun y => dx u y t) - (fun y => dx v y t) := by
    funext y
    exact dx_sub (hu y).differentiableAt (hv y).differentiableAt
  rw [hfun]
  exact deriv_sub hu2.differentiableAt hv2.differentiableAt

theorem dt_sub {u v : Function2} {x t : ℝ}
    (hu : DifferentiableAt ℝ (fun s => u x s) t) (hv : DifferentiableAt ℝ (fun s => v x s) t) :
    dt (fun x t => u x t - v x t) x t = dt u x t - dt v x t := by
  simp only [dt]
  exact deriv_sub hu hv

theorem derivWithin_Iio_eq_of_hasDerivAt {f : ℝ → ℝ} {x d : ℝ} (h : HasDerivAt f d x) :
    derivWithin f (Iio x) x = d :=
  h.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio x)

theorem derivWithin_Ioi_eq_of_hasDerivAt {f : ℝ → ℝ} {x d : ℝ} (h : HasDerivAt f d x) :
    derivWithin f (Ioi x) x = d :=
  h.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi x)

theorem interfaceJump_eq_zero_of_hasDerivAt {P : EquationData} {u : Function2} {t d : ℝ}
    (h : HasDerivAt (fun x => u x t) d (P.x0 t)) : interfaceJump P u t = 0 := by
  have h1 := derivWithin_Ioi_eq_of_hasDerivAt h
  have h2 := derivWithin_Iio_eq_of_hasDerivAt h
  simp only [interfaceJump, h1, h2, sub_self]

theorem interfaceJump_sub {P : EquationData} {v w : Function2} {t : ℝ}
    (hv1 : DifferentiableWithinAt ℝ (fun x => v x t) (Ioi (P.x0 t)) (P.x0 t))
    (hv2 : DifferentiableWithinAt ℝ (fun x => v x t) (Iio (P.x0 t)) (P.x0 t))
    (hw1 : DifferentiableWithinAt ℝ (fun x => w x t) (Ioi (P.x0 t)) (P.x0 t))
    (hw2 : DifferentiableWithinAt ℝ (fun x => w x t) (Iio (P.x0 t)) (P.x0 t)) :
    interfaceJump P (fun x t => v x t - w x t) t =
      interfaceJump P v t - interfaceJump P w t := by
  have hR : derivWithin (fun x => v x t - w x t) (Ioi (P.x0 t)) (P.x0 t) =
      derivWithin (fun x => v x t) (Ioi (P.x0 t)) (P.x0 t) -
        derivWithin (fun x => w x t) (Ioi (P.x0 t)) (P.x0 t) :=
    derivWithin_sub hv1 hw1
  have hL : derivWithin (fun x => v x t - w x t) (Iio (P.x0 t)) (P.x0 t) =
      derivWithin (fun x => v x t) (Iio (P.x0 t)) (P.x0 t) -
        derivWithin (fun x => w x t) (Iio (P.x0 t)) (P.x0 t) :=
    derivWithin_sub hv2 hw2
  simp only [interfaceJump, hR, hL]
  ring

theorem isOpen_leftOpen {P : EquationData} (hx : Continuous P.x0) : IsOpen (leftOpen P.x0) := by
  have h1 : IsOpen {p : ℝ × ℝ | -1 < p.1} :=
    isOpen_lt (continuous_const : Continuous fun _ : ℝ × ℝ => (-1 : ℝ)) continuous_fst
  have h2 : IsOpen {p : ℝ × ℝ | p.1 < P.x0 p.2} :=
    isOpen_lt continuous_fst (hx.comp continuous_snd)
  simpa only [leftOpen, ofPred_and] using h1.inter h2

theorem isOpen_rightOpen {P : EquationData} (hx : Continuous P.x0) : IsOpen (rightOpen P.x0) := by
  have h1 : IsOpen {p : ℝ × ℝ | P.x0 p.2 < p.1} :=
    isOpen_lt (hx.comp continuous_snd) continuous_fst
  have h2 : IsOpen {p : ℝ × ℝ | p.1 < 1} :=
    isOpen_lt continuous_fst (continuous_const : Continuous fun _ : ℝ × ℝ => (1 : ℝ))
  simpa only [rightOpen, ofPred_and] using h1.inter h2

theorem isOpen_futureOpen (τ : ℝ) : IsOpen (futureOpen τ) := by
  have h1 : IsOpen {p : ℝ × ℝ | p.1 ∈ Ioo (-1 : ℝ) 1} :=
    isOpen_Ioo.preimage continuous_fst
  have h2 : IsOpen {p : ℝ × ℝ | τ < p.2} :=
    isOpen_lt continuous_const continuous_snd
  simpa only [futureOpen, ofPred_and, mem_Ioo] using h1.inter h2

theorem strict_budget_signs_proof (P : EquationData) (ε : ℝ) (α β : Function2)
    (hε : 0 < ε) (hB : StrictResidualBudget P ε α β) :
    (∀ p ∈ leftOpen P.x0,
      0 < physicalResidual P.Am P.fm ε α p.1 p.2 ∧
      physicalResidual P.Am P.fm ε β p.1 p.2 < 0) ∧
    (∀ p ∈ rightOpen P.x0,
      0 < physicalResidual P.Ap P.fp ε α p.1 p.2 ∧
      physicalResidual P.Ap P.fp ε β p.1 p.2 < 0) := by
  obtain ⟨c, hc, C, hC, Rαm, Rαp, Rβm, Rβp, hbud, hL, hR⟩ := hB
  have hε2 : (0 : ℝ) < ε ^ 2 := by positivity
  have hε3 : (0 : ℝ) < ε ^ 3 := by positivity
  have hshift : C * ε ^ 3 ≤ ε ^ 2 * (c / 2) := by
    have h : C * ε ^ 3 = ε ^ 2 * (C * ε) := by ring
    rw [h]
    exact mul_le_mul_of_nonneg_left hbud hε2.le
  have hcpos : 0 < ε ^ 2 * c := mul_pos hε2 hc
  constructor
  · rintro p ⟨h1, h2⟩
    obtain ⟨hca, hcb, ha, hb⟩ := hL p ⟨h1, h2⟩
    have ha' := (abs_le.mp ha).1
    have hb' := (abs_le.mp hb).2
    refine ⟨?_, ?_⟩
    · nlinarith [hca, hshift, ha', hε3, hcpos]
    · nlinarith [hcb, hshift, hb', hε3, hcpos]
  · rintro p ⟨h1, h2⟩
    obtain ⟨hca, hcb, ha, hb⟩ := hR p ⟨h1, h2⟩
    have ha' := (abs_le.mp ha).1
    have hb' := (abs_le.mp hb).2
    refine ⟨?_, ?_⟩
    · nlinarith [hca, hshift, ha', hε3, hcpos]
    · nlinarith [hcb, hshift, hb', hε3, hcpos]

theorem spatialC1On_sub {S : Set (ℝ × ℝ)} (_hS : IsOpen S) {u v : Function2}
    (hu : SpatialC1On u S) (hv : SpatialC1On v S) :
    SpatialC1On (fun x t => u x t - v x t) S where
  continuous := hu.continuous.sub hv.continuous
  has_dx := by
    intro p hp
    have h1 := hu.has_dx p hp
    have h2 := hv.has_dx p hp
    have hdx := dx_sub h1.differentiableAt h2.differentiableAt
    rw [hdx]
    exact h1.sub h2
  continuous_dx := by
    intro p0 hp0
    have heq : (fun p : ℝ × ℝ => dx (fun x t => u x t - v x t) p.1 p.2)
        =ᶠ[𝓝[S] p0] ((fun p : ℝ × ℝ => dx u p.1 p.2) - fun p : ℝ × ℝ => dx v p.1 p.2) := by
      filter_upwards [self_mem_nhdsWithin] with p hp
      exact dx_sub (hu.has_dx p hp).differentiableAt (hv.has_dx p hp).differentiableAt
    exact ContinuousWithinAt.congr_of_eventuallyEq_of_mem
      ((hu.continuous_dx.sub hv.continuous_dx) p0 hp0) heq hp0

theorem parabolicC21On_sub {S : Set (ℝ × ℝ)} (hS : IsOpen S) {u v : Function2}
    (hu : ParabolicC21On u S) (hv : ParabolicC21On v S) :
    ParabolicC21On (fun x t => u x t - v x t) S := by
  have hnb : ∀ {p : ℝ × ℝ}, p ∈ S → {x : ℝ | (x, p.2) ∈ S} ∈ 𝓝 p.1 := by
    intro p hp
    have hcont : Continuous fun x : ℝ => (x, p.2) :=
      continuous_id.prodMk continuous_const
    exact (hcont.continuousAt (x := p.1)).preimage_mem_nhds (hS.mem_nhds hp)
  have hdxeq : ∀ {p : ℝ × ℝ}, p ∈ S →
      (fun x => dx (fun x t => u x t - v x t) x p.2)
        =ᶠ[𝓝 p.1] ((fun x => dx u x p.2) - fun x => dx v x p.2) := by
    intro p hp
    filter_upwards [hnb hp] with x hx
    exact dx_sub (hu.has_dx (x, p.2) hx).differentiableAt
      (hv.has_dx (x, p.2) hx).differentiableAt
  have hdxxval : ∀ p ∈ S,
      dxx (fun x t => u x t - v x t) p.1 p.2 = dxx u p.1 p.2 - dxx v p.1 p.2 := by
    intro p hp
    simp only [dxx]
    exact (hdxeq hp).deriv_eq.trans
      (deriv_sub (hu.has_dxx p hp).differentiableAt (hv.has_dxx p hp).differentiableAt)
  have hdtval : ∀ p ∈ S,
      dt (fun x t => u x t - v x t) p.1 p.2 = dt u p.1 p.2 - dt v p.1 p.2 := by
    intro p hp
    exact dt_sub (hu.has_dt p hp).differentiableAt (hv.has_dt p hp).differentiableAt
  exact
    { toSpatialC1On := spatialC1On_sub hS hu.toSpatialC1On hv.toSpatialC1On
      has_dxx := by
        intro p hp
        have hval := hdxxval p hp
        rw [hval]
        exact (hdxeq hp).hasDerivAt_iff.mpr ((hu.has_dxx p hp).sub (hv.has_dxx p hp))
      has_dt := by
        intro p hp
        have hval := hdtval p hp
        rw [hval]
        exact (hu.has_dt p hp).sub (hv.has_dt p hp)
      continuous_dxx := by
        intro p0 hp0
        have heq : (fun p : ℝ × ℝ => dxx (fun x t => u x t - v x t) p.1 p.2)
            =ᶠ[𝓝[S] p0]
              ((fun p : ℝ × ℝ => dxx u p.1 p.2) - fun p : ℝ × ℝ => dxx v p.1 p.2) := by
          filter_upwards [self_mem_nhdsWithin] with p hp
          exact hdxxval p hp
        exact ContinuousWithinAt.congr_of_eventuallyEq_of_mem
          ((hu.continuous_dxx.sub hv.continuous_dxx) p0 hp0) heq hp0
      continuous_dt := by
        intro p0 hp0
        have heq : (fun p : ℝ × ℝ => dt (fun x t => u x t - v x t) p.1 p.2)
            =ᶠ[𝓝[S] p0]
              ((fun p : ℝ × ℝ => dt u p.1 p.2) - fun p : ℝ × ℝ => dt v p.1 p.2) := by
          filter_upwards [self_mem_nhdsWithin] with p hp
          exact hdtval p hp
        exact ContinuousWithinAt.congr_of_eventuallyEq_of_mem
          ((hu.continuous_dt.sub hv.continuous_dt) p0 hp0) heq hp0 }

theorem futureTraces_sub {P : EquationData} {τ : ℝ} {v w : Function2}
    (hv : FutureTraces P τ v) (hw : FutureTraces P τ w) :
    FutureTraces P τ (fun x t => v x t - w x t) where
  left := by
    intro t ht
    have h1 := hv.left t ht
    have h2 := hw.left t ht
    have hval : derivWithin (fun x => v x t - w x t) (Iio (P.x0 t)) (P.x0 t) =
        derivWithin (fun x => v x t) (Iio (P.x0 t)) (P.x0 t) -
          derivWithin (fun x => w x t) (Iio (P.x0 t)) (P.x0 t) :=
      derivWithin_sub h1.differentiableWithinAt h2.differentiableWithinAt
    rw [hval]
    exact h1.sub h2
  right := by
    intro t ht
    have h1 := hv.right t ht
    have h2 := hw.right t ht
    have hval : derivWithin (fun x => v x t - w x t) (Ioi (P.x0 t)) (P.x0 t) =
        derivWithin (fun x => v x t) (Ioi (P.x0 t)) (P.x0 t) -
          derivWithin (fun x => w x t) (Ioi (P.x0 t)) (P.x0 t) :=
      derivWithin_sub h1.differentiableWithinAt h2.differentiableWithinAt
    rw [hval]
    exact h1.sub h2

theorem interfaceTraces_sub {P : EquationData} {v w : Function2}
    (hv : InterfaceTraces v P.x0) (hw : InterfaceTraces w P.x0) :
    InterfaceTraces (fun x t => v x t - w x t) P.x0 where
  left := by
    intro t
    have h1 := hv.left t
    have h2 := hw.left t
    have hval : derivWithin (fun x => v x t - w x t) (Iio (P.x0 t)) (P.x0 t) =
        derivWithin (fun x => v x t) (Iio (P.x0 t)) (P.x0 t) -
          derivWithin (fun x => w x t) (Iio (P.x0 t)) (P.x0 t) :=
      derivWithin_sub h1.differentiableWithinAt h2.differentiableWithinAt
    rw [hval]
    exact h1.sub h2
  right := by
    intro t
    have h1 := hv.right t
    have h2 := hw.right t
    have hval : derivWithin (fun x => v x t - w x t) (Ioi (P.x0 t)) (P.x0 t) =
        derivWithin (fun x => v x t) (Ioi (P.x0 t)) (P.x0 t) -
          derivWithin (fun x => w x t) (Ioi (P.x0 t)) (P.x0 t) :=
      derivWithin_sub h1.differentiableWithinAt h2.differentiableWithinAt
    rw [hval]
    exact h1.sub h2

theorem ibClass_sub {P : EquationData} {τ : ℝ} {v w : Function2}
    (hx : Continuous P.x0) (hv : IBClass P τ v) (hw : IBClass P τ w) :
    IBClass P τ (fun x t => v x t - w x t) where
  continuous := hv.continuous.sub hw.continuous
  parabolic_m := parabolicC21On_sub ((isOpen_leftOpen hx).inter (isOpen_futureOpen τ))
    hv.parabolic_m hw.parabolic_m
  parabolic_p := parabolicC21On_sub ((isOpen_rightOpen hx).inter (isOpen_futureOpen τ))
    hv.parabolic_p hw.parabolic_p
  traces := futureTraces_sub hv.traces hw.traces

theorem periodicClass_sub {P : EquationData} {v w : Function2}
    (hx : Continuous P.x0) (hv : PeriodicClass P v) (hw : PeriodicClass P w) :
    PeriodicClass P (fun x t => v x t - w x t) where
  continuous := hv.continuous.sub hw.continuous
  parabolic_m := parabolicC21On_sub (isOpen_leftOpen hx) hv.parabolic_m hw.parabolic_m
  parabolic_p := parabolicC21On_sub (isOpen_rightOpen hx) hv.parabolic_p hw.parabolic_p
  traces := interfaceTraces_sub hv.traces hw.traces
  periodic := by
    intro x hx1 t
    show (v x (t + P.T) - w x (t + P.T)) = v x t - w x t
    rw [hv.periodic x hx1 t, hw.periodic x hx1 t]

theorem second_deriv_nonneg_of_localMin {g g' : ℝ → ℝ} {x g'' η : ℝ}
    (hη : 0 < η)
    (hg : ∀ y ∈ Ioo (x - η) (x + η), HasDerivAt g (g' y) y)
    (hg' : HasDerivAt g' g'' x)
    (hmin : ∀ y, |y - x| < η → g x ≤ g y) : 0 ≤ g'' := by
  have hgx : g' x = 0 := by
    have h1 : HasDerivAt g (g' x) x := hg x (by constructor <;> linarith)
    refine IsLocalMin.hasDerivAt_eq_zero ?_ h1
    show ∀ᶠ y in 𝓝 x, g x ≤ g y
    rw [Metric.eventually_nhds_iff]
    refine ⟨η, hη, fun y hy => ?_⟩
    exact hmin y (by simpa [Real.dist_eq] using hy)
  have step : ∀ h : ℝ, 0 < h → h < η → ∃ c ∈ Ioo x (x + h), 0 ≤ g' c := by
    intro h hh hhη
    have hcont : ContinuousOn g (Icc x (x + h)) := by
      intro y hy
      exact ((hg y (by constructor <;> linarith [hy.1, hy.2])).continuousAt).continuousWithinAt
    have hdiff : DifferentiableOn ℝ g (Ioo x (x + h)) := by
      intro y hy
      exact ((hg y (by constructor <;> linarith [hy.1, hy.2])).differentiableAt).differentiableWithinAt
    obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope g (by linarith) hcont hdiff
    refine ⟨c, hc, ?_⟩
    rw [← (hg c (by constructor <;> linarith [hc.1, hc.2])).deriv, hcd]
    have hmono : g x ≤ g (x + h) := by
      refine hmin (x + h) ?_
      rw [show x + h - x = h by ring, abs_of_pos hh]
      exact hhη
    exact div_nonneg (by linarith) (by linarith)
  choose c hc hcpos using fun n : ℕ =>
    step (η / (2 * ((n : ℝ) + 1))) (by positivity) (by
      have hpos : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
      rw [div_lt_iff₀ hpos]
      nlinarith [hη])
  have hcpos' : ∀ n : ℕ, x < c n := fun n => (hc n).1
  have hle : ∀ n : ℕ, c n - x ≤ η / 2 * (1 / ((n : ℝ) + 1)) := fun n => by
    have h2 := (hc n).2
    have heq : η / (2 * ((n : ℝ) + 1)) = η / 2 * (1 / ((n : ℝ) + 1)) := by
      field_simp
    linarith
  have hcnonneg : ∀ n : ℕ, 0 ≤ c n - x := fun n => by linarith [hcpos' n]
  have hzero : Tendsto (fun n : ℕ => c n - x) atTop (𝓝 0) := by
    have hbase : Tendsto (fun n : ℕ => η / 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 (η / 2 * 0)) :=
      Tendsto.const_mul (η / 2) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [mul_zero] at hbase
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbase hcnonneg hle
  have hct : Tendsto c atTop (𝓝 x) := by
    have h := (tendsto_const_nhds (x := x)).add hzero
    simpa using h
  have hcne : ∀ᶠ n : ℕ in atTop, c n ≠ x := by
    filter_upwards with n
    exact ne_of_gt (hcpos' n)
  have hcwithin : Tendsto c atTop (𝓝[≠] x) := tendsto_nhdsWithin_iff.mpr ⟨hct, hcne⟩
  have hslopeT : Tendsto (fun n : ℕ => slope g' x (c n)) atTop (𝓝 g'') :=
    hg'.tendsto_slope.comp hcwithin
  have hbound : ∀ n : ℕ, slope g' x (c n) ∈ Ici (0 : ℝ) := by
    intro n
    show 0 ≤ slope g' x (c n)
    rw [slope_fun_def_field, hgx]
    exact div_nonneg (by linarith [hcpos n]) (by linarith [hcpos' n])
  exact isClosed_Ici.mem_of_tendsto hslopeT (Eventually.of_forall hbound)

theorem linearOp_pos_of_neg_interior_min {ε : ℝ} {b c w : Function2} {p : ℝ × ℝ} {η : ℝ}
    (hε : 0 < ε) (hη : 0 < η)
    (hmin : ∀ q : ℝ × ℝ, |q.1 - p.1| < η → |q.2 - p.2| < η → w p.1 p.2 ≤ w q.1 q.2)
    (hdx : ∀ y, HasDerivAt (fun z => w z p.2) (dx w y p.2) y)
    (hdxx : HasDerivAt (fun y => dx w y p.2) (dxx w p.1 p.2) p.1)
    (hdt : HasDerivAt (fun s => w p.1 s) (dt w p.1 p.2) p.2)
    (hneg : w p.1 p.2 < 0) (hc : 0 < c p.1 p.2) :
    0 < linearOp ε b c w p.1 p.2 := by
  obtain ⟨hdx0, hdt0⟩ := section_deriv_eq_zero_of_le hη hmin
  have hdxval : dx w p.1 p.2 = 0 := hdx0 _ (hdx p.1)
  have hdtval : dt w p.1 p.2 = 0 := hdt0 _ hdt
  have hdxxnn : 0 ≤ dxx w p.1 p.2 :=
    second_deriv_nonneg_of_localMin hη (fun y _ => hdx y) hdxx
      (fun y hy => hmin (y, p.2) (by simpa [Real.dist_eq] using hy) (by simpa using hη))
  have h1 : 0 ≤ ε * dxx w p.1 p.2 := mul_nonneg hε.le hdxxnn
  have h2 : 0 < -(c p.1 p.2 * w p.1 p.2) := by nlinarith [hc, hneg]
  have : linearOp ε b c w p.1 p.2 = ε * dxx w p.1 p.2 + -(c p.1 p.2 * w p.1 p.2) := by
    simp only [linearOp, hdxval, hdtval]
    ring
  rw [this]
  linarith

end Rev126ReviewPlanD4
