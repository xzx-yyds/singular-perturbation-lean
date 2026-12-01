import SingularPerturbation.Rev127D4Weight

set_option autoImplicit false
open Set Filter
open scoped Topology intervalIntegral ContDiff
open DiplomPhysical
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularData

namespace Rev126ReviewPlanD4

variable {P : EquationData} {ε : ℝ} {bm bp cm cp w θ : Function2}

theorem mem_closedStrip_iff {p : ℝ × ℝ} : p ∈ closedStrip ↔ p.1 ∈ Icc (-1 : ℝ) 1 := by
  simp [closedStrip]

theorem mem_leftOpen_iff {p : ℝ × ℝ} : p ∈ leftOpen P.x0 ↔ -1 < p.1 ∧ p.1 < P.x0 p.2 := Iff.rfl
theorem mem_rightOpen_iff {p : ℝ × ℝ} : p ∈ rightOpen P.x0 ↔ P.x0 p.2 < p.1 ∧ p.1 < 1 := Iff.rfl

theorem leftOpen_subset_closedStrip (hgeom : PhysicalGeometry P) :
    leftOpen P.x0 ⊆ closedStrip := by
  rintro p ⟨h1, h2⟩
  have h3 := (hgeom.interface_inside p.2).2
  exact mem_closedStrip_iff.mpr ⟨by linarith, by linarith⟩

theorem rightOpen_subset_closedStrip (hgeom : PhysicalGeometry P) :
    rightOpen P.x0 ⊆ closedStrip := by
  rintro p ⟨h1, h2⟩
  have h3 := (hgeom.interface_inside p.2).1
  exact mem_closedStrip_iff.mpr ⟨by linarith, by linarith⟩

theorem leftOpen_subset_futureClosed (τ : ℝ) : leftOpen P.x0 ∩ futureOpen τ ⊆ futureClosed τ := by
  rintro p ⟨⟨h1, h2⟩, h3, h4⟩
  exact ⟨⟨h3.1.le, h3.2.le⟩, le_of_lt h4⟩

theorem rightOpen_subset_futureClosed (τ : ℝ) : rightOpen P.x0 ∩ futureOpen τ ⊆ futureClosed τ := by
  rintro p ⟨⟨h1, h2⟩, h3, h4⟩
  exact ⟨⟨h3.1.le, h3.2.le⟩, le_of_lt h4⟩

theorem leftClosed_subset_closedStrip (hgeom : PhysicalGeometry P) :
    leftClosed P.x0 ⊆ closedStrip := by
  rintro p ⟨h1, h2⟩
  have h3 := (hgeom.interface_inside p.2).2
  exact mem_closedStrip_iff.mpr ⟨h1, by linarith⟩

theorem periodicClass_quo (hgeom : PhysicalGeometry P) (hw : PeriodicClass P w)
    (hθ : PeriodicClass P θ) (hθpos : ∀ p ∈ closedStrip, 0 < θ p.1 p.2) :
    PeriodicClass P (quoF w θ) where
  continuous := hw.continuous.div hθ.continuous (fun p hp => (hθpos p hp).ne')
  parabolic_m :=
    parabolicC21On_quo (isOpen_leftOpen hgeom.interface_continuous) hw.parabolic_m hθ.parabolic_m
      (fun p hp => (hθpos p (leftOpen_subset_closedStrip hgeom hp)).ne')
  parabolic_p :=
    parabolicC21On_quo (isOpen_rightOpen hgeom.interface_continuous) hw.parabolic_p hθ.parabolic_p
      (fun p hp => (hθpos p (rightOpen_subset_closedStrip hgeom hp)).ne')
  traces := by
    have hne : ∀ t, θ (P.x0 t) t ≠ 0 := fun t =>
      (hθpos (P.x0 t, t) (mem_closedStrip_iff.mpr ⟨(hgeom.interface_inside t).1.le,
        (hgeom.interface_inside t).2.le⟩)).ne'
    refine ⟨?_, ?_⟩
    · intro t
      have h := (hw.traces.left t).div (hθ.traces.left t) (hne t)
      have h' : HasDerivWithinAt (fun x => w x t / θ x t)
          ((derivWithin (fun x => w x t) (Iio (P.x0 t)) (P.x0 t) * θ (P.x0 t) t -
            w (P.x0 t) t * derivWithin (fun x => θ x t) (Iio (P.x0 t)) (P.x0 t)) /
            (θ (P.x0 t) t) ^ 2) (Iio (P.x0 t)) (P.x0 t) := h
      have hval := h'.derivWithin (uniqueDiffWithinAt_Iio (P.x0 t))
      show HasDerivWithinAt (fun x => w x t / θ x t)
        (derivWithin (fun x => w x t / θ x t) (Iio (P.x0 t)) (P.x0 t))
        (Iio (P.x0 t)) (P.x0 t)
      rw [hval]
      exact h'
    · intro t
      have h := (hw.traces.right t).div (hθ.traces.right t) (hne t)
      have h' : HasDerivWithinAt (fun x => w x t / θ x t)
          ((derivWithin (fun x => w x t) (Ioi (P.x0 t)) (P.x0 t) * θ (P.x0 t) t -
            w (P.x0 t) t * derivWithin (fun x => θ x t) (Ioi (P.x0 t)) (P.x0 t)) /
            (θ (P.x0 t) t) ^ 2) (Ioi (P.x0 t)) (P.x0 t) := h
      have hval := h'.derivWithin (uniqueDiffWithinAt_Ioi (P.x0 t))
      show HasDerivWithinAt (fun x => w x t / θ x t)
        (derivWithin (fun x => w x t / θ x t) (Ioi (P.x0 t)) (P.x0 t))
        (Ioi (P.x0 t)) (P.x0 t)
      rw [hval]
      exact h'
  periodic := by
    intro x hx t
    show w x (t + P.T) / θ x (t + P.T) = w x t / θ x t
    rw [hw.periodic x hx t, hθ.periodic x hx t]

theorem interfaceJump_quo (hwt : InterfaceTraces w P.x0) (hθt : InterfaceTraces θ P.x0)
    (hθne : ∀ t, θ (P.x0 t) t ≠ 0) (t : ℝ) :
    interfaceJump P (quoF w θ) t =
      (interfaceJump P w t * θ (P.x0 t) t - w (P.x0 t) t * interfaceJump P θ t)
        / (θ (P.x0 t) t) ^ 2 := by
  have hR := (hwt.right t).div (hθt.right t) (hθne t)
  have hR' : HasDerivWithinAt (fun x => w x t / θ x t)
      ((derivWithin (fun x => w x t) (Ioi (P.x0 t)) (P.x0 t) * θ (P.x0 t) t -
        w (P.x0 t) t * derivWithin (fun x => θ x t) (Ioi (P.x0 t)) (P.x0 t)) /
        (θ (P.x0 t) t) ^ 2) (Ioi (P.x0 t)) (P.x0 t) := hR
  have hvR := hR'.derivWithin (uniqueDiffWithinAt_Ioi (P.x0 t))
  have hL := (hwt.left t).div (hθt.left t) (hθne t)
  have hL' : HasDerivWithinAt (fun x => w x t / θ x t)
      ((derivWithin (fun x => w x t) (Iio (P.x0 t)) (P.x0 t) * θ (P.x0 t) t -
        w (P.x0 t) t * derivWithin (fun x => θ x t) (Iio (P.x0 t)) (P.x0 t)) /
        (θ (P.x0 t) t) ^ 2) (Iio (P.x0 t)) (P.x0 t) := hL
  have hvL := hL'.derivWithin (uniqueDiffWithinAt_Iio (P.x0 t))
  simp only [interfaceJump, quoF] at hvR hvL ⊢
  rw [hvR, hvL]
  ring

theorem negativeJumpOn_quo (hwt : InterfaceTraces w P.x0) (hgeom : PhysicalGeometry P)
    (hθ : PeriodicClass P θ)
    (hθpos : ∀ p ∈ closedStrip, 0 < θ p.1 p.2) (hjw : NegativeJumpOn P w univ)
    (hjθ : ∀ t, interfaceJump P θ t ≤ 0) :
    NegativeJumpOn P (quoF w θ) univ := by
  intro t _ hneg
  have hmem : (P.x0 t, t) ∈ closedStrip :=
    mem_closedStrip_iff.mpr ⟨(hgeom.interface_inside t).1.le, (hgeom.interface_inside t).2.le⟩
  have hθp : 0 < θ (P.x0 t) t := hθpos (P.x0 t, t) hmem
  have hwneg : w (P.x0 t) t < 0 := by
    have h1 : quoF w θ (P.x0 t) t = w (P.x0 t) t / θ (P.x0 t) t := rfl
    rw [h1] at hneg
    by_contra hle
    have hle' : 0 ≤ w (P.x0 t) t := not_lt.mp hle
    have : 0 ≤ w (P.x0 t) t / θ (P.x0 t) t := div_nonneg hle' hθp.le
    linarith
  have hj := hjw t trivial hwneg
  have hj2 := hjθ t
  have hval := interfaceJump_quo (P := P) (w := w) (θ := θ) hwt hθ.traces
    (fun s => (hθpos (P.x0 s, s) (mem_closedStrip_iff.mpr ⟨(hgeom.interface_inside s).1.le,
      (hgeom.interface_inside s).2.le⟩)).ne') t
  rw [hval]
  have hnum : interfaceJump P w t * θ (P.x0 t) t - w (P.x0 t) t * interfaceJump P θ t ≤ 0 := by
    have h1 : interfaceJump P w t * θ (P.x0 t) t ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hj hθp.le
    have h2 : 0 ≤ w (P.x0 t) t * interfaceJump P θ t :=
      mul_nonneg_of_nonpos_of_nonpos hwneg.le hj2
    linarith
  have hsq : (0 : ℝ) < (θ (P.x0 t) t) ^ 2 := by positivity
  exact div_nonpos_of_nonpos_of_nonneg hnum hsq.le

theorem mem_nhds_slice_t {S : Set (ℝ × ℝ)} (hS : IsOpen S) {p : ℝ × ℝ} (hp : p ∈ S) :
    {t : ℝ | (p.1, t) ∈ S} ∈ 𝓝 p.2 := by
  have hcont : Continuous fun t : ℝ => (p.1, t) := continuous_const.prodMk continuous_id
  exact (hcont.continuousAt (x := p.2)).preimage_mem_nhds (hS.mem_nhds hp)

theorem quoDX_hasDerivAt {S : Set (ℝ × ℝ)} (hw : ParabolicC21On w S)
    (hθ : ParabolicC21On θ S) (hθpos : ∀ p ∈ S, θ p.1 p.2 ≠ 0) {p : ℝ × ℝ} (hp : p ∈ S) :
    HasDerivAt (fun x => quoDX w θ x p.2) (quoDXX w θ p.1 p.2) p.1 := by
  have hA : HasDerivAt (fun x => dx w x p.2) (dxx w p.1 p.2) p.1 := hw.has_dxx p hp
  have hB : HasDerivAt (fun x => θ x p.2) (dx θ p.1 p.2) p.1 := hθ.has_dx p hp
  have hC : HasDerivAt (fun x => w x p.2) (dx w p.1 p.2) p.1 := hw.has_dx p hp
  have hD : HasDerivAt (fun x => dx θ x p.2) (dxx θ p.1 p.2) p.1 := hθ.has_dxx p hp
  have hnum : HasDerivAt
      (fun x => dx w x p.2 * θ x p.2 - w x p.2 * dx θ x p.2)
      (dxx w p.1 p.2 * θ p.1 p.2 + dx w p.1 p.2 * dx θ p.1 p.2 -
        (dx w p.1 p.2 * dx θ p.1 p.2 + w p.1 p.2 * dxx θ p.1 p.2)) p.1 :=
    (hA.mul hB).sub (hC.mul hD)
  have hden : HasDerivAt (fun x => (θ x p.2) ^ 2) (2 * θ p.1 p.2 * dx θ p.1 p.2) p.1 := by
    have h := hB.pow 2
    have hv : ((2 : ℕ) : ℝ) * θ p.1 p.2 ^ (2 - 1) * dx θ p.1 p.2 = 2 * θ p.1 p.2 * dx θ p.1 p.2 := by
      norm_num
    rw [hv] at h
    exact h
  exact hnum.div hden (pow_ne_zero 2 (hθpos p hp))

theorem dx_quoF_mul {S : Set (ℝ × ℝ)} (hS : IsOpen S) (hw : ParabolicC21On w S)
    (hθ : ParabolicC21On θ S) (hθpos : ∀ p ∈ S, θ p.1 p.2 ≠ 0) {p : ℝ × ℝ} (hp : p ∈ S) :
    dx w p.1 p.2 = quoDX w θ p.1 p.2 * θ p.1 p.2 + quoF w θ p.1 p.2 * dx θ p.1 p.2 := by
  have hprod := (quoF_dx hw hθ hθpos hp).mul (hθ.has_dx p hp)
  have hev : (fun x => quoF w θ x p.2 * θ x p.2) =ᶠ[𝓝 p.1] (fun x => w x p.2) := by
    filter_upwards [mem_nhds_slice hS hp] with x hx
    exact div_mul_cancel₀ _ (hθpos (x, p.2) hx)
  exact hprod.congr_of_eventuallyEq hev.symm |>.deriv

theorem dt_quoF_mul {S : Set (ℝ × ℝ)} (hS : IsOpen S) (hw : ParabolicC21On w S)
    (hθ : ParabolicC21On θ S) (hθpos : ∀ p ∈ S, θ p.1 p.2 ≠ 0) {p : ℝ × ℝ} (hp : p ∈ S) :
    dt w p.1 p.2 = quoDT w θ p.1 p.2 * θ p.1 p.2 + quoF w θ p.1 p.2 * dt θ p.1 p.2 := by
  have hquot := (hw.has_dt p hp).div (hθ.has_dt p hp) (hθpos p hp)
  have hprod := hquot.mul (hθ.has_dt p hp)
  have hev : (fun s => quoF w θ p.1 s * θ p.1 s) =ᶠ[𝓝 p.2] (fun s => w p.1 s) := by
    filter_upwards [mem_nhds_slice_t hS hp] with s hs
    exact div_mul_cancel₀ _ (hθpos (p.1, s) hs)
  exact hprod.congr_of_eventuallyEq hev.symm |>.deriv

theorem dxx_quoF_mul {S : Set (ℝ × ℝ)} (hS : IsOpen S) (hw : ParabolicC21On w S)
    (hθ : ParabolicC21On θ S) (hθpos : ∀ p ∈ S, θ p.1 p.2 ≠ 0) {p : ℝ × ℝ} (hp : p ∈ S) :
    dxx w p.1 p.2 = quoDXX w θ p.1 p.2 * θ p.1 p.2
      + 2 * (quoDX w θ p.1 p.2 * dx θ p.1 p.2) + quoF w θ p.1 p.2 * dxx θ p.1 p.2 := by
  have hev : (fun x => dx w x p.2)
      =ᶠ[𝓝 p.1] (fun x => quoDX w θ x p.2 * θ x p.2 + quoF w θ x p.2 * dx θ x p.2) := by
    filter_upwards [mem_nhds_slice hS hp] with x hx
    exact dx_quoF_mul hS hw hθ hθpos hx
  have hA : HasDerivAt (fun x => quoDX w θ x p.2) (quoDXX w θ p.1 p.2) p.1 :=
    quoDX_hasDerivAt hw hθ hθpos hp
  have hB : HasDerivAt (fun x => θ x p.2) (dx θ p.1 p.2) p.1 := hθ.has_dx p hp
  have hC : HasDerivAt (fun x => quoF w θ x p.2) (quoDX w θ p.1 p.2) p.1 := quoF_dx hw hθ hθpos hp
  have hD : HasDerivAt (fun x => dx θ x p.2) (dxx θ p.1 p.2) p.1 := hθ.has_dxx p hp
  have hsum := (hA.mul hB).add (hC.mul hD)
  have hd := hsum.deriv
  rw [show ((fun x => quoDX w θ x p.2) * (fun x => θ x p.2)
        + (fun x => quoF w θ x p.2) * (fun x => dx θ x p.2))
      = (fun x => quoDX w θ x p.2 * θ x p.2 + quoF w θ x p.2 * dx θ x p.2) from rfl] at hd
  rw [show dxx w p.1 p.2 = deriv (fun x => dx w x p.2) p.1 from rfl, hev.deriv_eq, hd]
  ring

theorem linearOp_offset (b c b' c' u : Function2) (ε x t : ℝ) :
    linearOp ε b' c' u x t =
      linearOp ε b c u x t - (b' x t - b x t) * dx u x t - (c' x t - c x t) * u x t := by
  simp only [linearOp]; ring

theorem linearOp_quoF {S : Set (ℝ × ℝ)} (hS : IsOpen S) (hw : ParabolicC21On w S)
    (hθ : ParabolicC21On θ S) (hθpos : ∀ p ∈ S, θ p.1 p.2 ≠ 0) {b c : Function2}
    {p : ℝ × ℝ} (hp : p ∈ S) :
    linearOp ε b c w p.1 p.2 =
      θ p.1 p.2 * linearOp ε (fun x t => b x t - 2 * ε * (dx θ x t / θ x t))
        (fun x t => -(linearOp ε b c θ x t) / θ x t) (quoF w θ) p.1 p.2 := by
  have hdxw := dx_quoF_mul hS hw hθ hθpos hp
  have hdtw := dt_quoF_mul hS hw hθ hθpos hp
  have hdxxw := dxx_quoF_mul hS hw hθ hθpos hp
  have hdxxφ : dxx (quoF w θ) p.1 p.2 = quoDXX w θ p.1 p.2 :=
    quoF_dxx_value hS hw hθ hθpos hp
  have hdtφ : dt (quoF w θ) p.1 p.2 = quoDT w θ p.1 p.2 :=
    ((hw.has_dt p hp).div (hθ.has_dt p hp) (hθpos p hp)).deriv
  have hdxφ : dx (quoF w θ) p.1 p.2 = quoDX w θ p.1 p.2 :=
    (quoF_dx hw hθ hθpos hp).deriv
  have hθne := hθpos p hp
  have hwval : w p.1 p.2 = quoF w θ p.1 p.2 * θ p.1 p.2 :=
    (div_mul_cancel₀ (w p.1 p.2) hθne).symm
  simp only [linearOp] at hdxxφ hdtφ hdxφ hdxw hdtw hdxxw hwval ⊢
  rw [hdxxw, hdtw, hdxw, hwval, hdxxφ, hdtφ, hdxφ]
  field_simp
  ring

theorem dx_of_eventuallyEq {u v : Function2} {p : ℝ × ℝ}
    (h : (fun q : ℝ × ℝ => u q.1 q.2) =ᶠ[𝓝 p] (fun q : ℝ × ℝ => v q.1 q.2)) :
    dx u p.1 p.2 = dx v p.1 p.2 := by
  have hc : Tendsto (fun x : ℝ => (x, p.2)) (𝓝 p.1) (𝓝 p) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hslice : (fun x => u x p.2) =ᶠ[𝓝 p.1] (fun x => v x p.2) := h.comp_tendsto hc
  exact hslice.deriv_eq

theorem slice_open {u v : Function2} {p : ℝ × ℝ}
    (h : (fun q : ℝ × ℝ => u q.1 q.2) =ᶠ[𝓝 p] (fun q : ℝ × ℝ => v q.1 q.2)) :
    ∃ V : Set (ℝ × ℝ), IsOpen V ∧ p ∈ V ∧ ∀ q ∈ V, u q.1 q.2 = v q.1 q.2 := by
  have h' : {q : ℝ × ℝ | u q.1 q.2 = v q.1 q.2} ∈ 𝓝 p := h
  obtain ⟨V, hVsub, hVopen, hpV⟩ := mem_nhds_iff.mp h'
  exact ⟨V, hVopen, hpV, hVsub⟩

theorem dxx_of_eventuallyEq {u v : Function2} {p : ℝ × ℝ}
    (h : (fun q : ℝ × ℝ => u q.1 q.2) =ᶠ[𝓝 p] (fun q : ℝ × ℝ => v q.1 q.2)) :
    dxx u p.1 p.2 = dxx v p.1 p.2 := by
  obtain ⟨V, hVopen, hpV, hVeq⟩ := slice_open h
  have hnb : ∀ᶠ x : ℝ in 𝓝 p.1, (x, p.2) ∈ V :=
    (continuous_id.prodMk continuous_const).continuousAt (hVopen.mem_nhds hpV)
  have hdxeq : (fun x => dx u x p.2) =ᶠ[𝓝 p.1] (fun x => dx v x p.2) := by
    filter_upwards [hnb] with x hx
    exact dx_of_eventuallyEq (Filter.eventually_of_mem (hVopen.mem_nhds hx) hVeq)
  exact hdxeq.deriv_eq

theorem dt_of_eventuallyEq {u v : Function2} {p : ℝ × ℝ}
    (h : (fun q : ℝ × ℝ => u q.1 q.2) =ᶠ[𝓝 p] (fun q : ℝ × ℝ => v q.1 q.2)) :
    dt u p.1 p.2 = dt v p.1 p.2 := by
  obtain ⟨V, hVopen, hpV, hVeq⟩ := slice_open h
  have hnb : ∀ᶠ t : ℝ in 𝓝 p.2, (p.1, t) ∈ V :=
    (continuous_const.prodMk continuous_id).continuousAt (hVopen.mem_nhds hpV)
  have hdteq : (fun t => u p.1 t) =ᶠ[𝓝 p.2] (fun t => v p.1 t) := by
    filter_upwards [hnb] with t ht
    exact hVeq _ ht
  exact hdteq.deriv_eq

theorem linearOp_eventuallyEq {b c u v : Function2} {ε : ℝ} {p : ℝ × ℝ}
    (hu : (fun q : ℝ × ℝ => u q.1 q.2) =ᶠ[𝓝 p] (fun q : ℝ × ℝ => v q.1 q.2)) :
    linearOp ε b c u p.1 p.2 = linearOp ε b c v p.1 p.2 := by
  simp only [linearOp, dx_of_eventuallyEq hu, dxx_of_eventuallyEq hu, dt_of_eventuallyEq hu,
    hu.eq_of_nhds]

theorem linearOp_congr_b {b b' c u : Function2} {ε : ℝ} {p : ℝ × ℝ}
    (h : (fun q : ℝ × ℝ => b q.1 q.2) =ᶠ[𝓝 p] (fun q : ℝ × ℝ => b' q.1 q.2)) :
    linearOp ε b c u p.1 p.2 = linearOp ε b' c u p.1 p.2 := by
  simp only [linearOp, h.eq_of_nhds]

theorem linearOp_congr_c {b c c' u : Function2} {ε : ℝ} {p : ℝ × ℝ}
    (h : (fun q : ℝ × ℝ => c q.1 q.2) =ᶠ[𝓝 p] (fun q : ℝ × ℝ => c' q.1 q.2)) :
    linearOp ε b c u p.1 p.2 = linearOp ε b c' u p.1 p.2 := by
  simp only [linearOp, h.eq_of_nhds]

theorem mergeL_eventuallyEq_left {P : EquationData} (hx0 : Continuous P.x0)
    {f g : Function2} {q : ℝ × ℝ} (hq : q ∈ leftOpen P.x0) :
    (fun p : ℝ × ℝ => mergeL P f g p.1 p.2) =ᶠ[𝓝 q] (fun p : ℝ × ℝ => f p.1 p.2) := by
  have hopen : leftOpen P.x0 ∈ 𝓝 q := (isOpen_leftOpen hx0).mem_nhds hq
  filter_upwards [hopen] with p hp
  exact mergeL_left hp

theorem mergeL_eventuallyEq_right {P : EquationData} (hx0 : Continuous P.x0)
    {f g : Function2} {q : ℝ × ℝ} (hq : q ∈ rightOpen P.x0) :
    (fun p : ℝ × ℝ => mergeL P f g p.1 p.2) =ᶠ[𝓝 q] (fun p : ℝ × ℝ => g p.1 p.2) := by
  have hopen : rightOpen P.x0 ∈ 𝓝 q := (isOpen_rightOpen hx0).mem_nhds hq
  filter_upwards [hopen] with p hp
  exact mergeL_right hp

theorem periodic_deriv_bound {P : EquationData} (hT : 0 < P.T)
    (hx0per : ∀ t, P.x0 (t + P.T) = P.x0 t) (hderivcont : Continuous (deriv P.x0)) :
    ∃ K ≥ 0, ∀ t, |deriv P.x0 t| ≤ K := by
  obtain ⟨K, hK0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) P.T) hderivcont.continuousOn
  have hderivper : Function.Periodic (deriv P.x0) P.T :=
    deriv_periodic_of_periodic hx0per
  have hK : ∀ t : ℝ, |deriv P.x0 t| ≤ K := by
    intro t
    obtain ⟨n, hn⟩ : ∃ n : ℤ, t - (n : ℝ) * P.T ∈ Icc (0 : ℝ) P.T := by
      refine ⟨⌊t / P.T⌋, ?_⟩
      constructor
      · have h1 : (⌊t / P.T⌋ : ℝ) * P.T ≤ t := by
          have h2 := mul_le_mul_of_nonneg_right (Int.floor_le (t / P.T)) hT.le
          rwa [div_mul_cancel₀ _ hT.ne'] at h2
        linarith
      · have h1 : t < ((⌊t / P.T⌋ : ℝ) + 1) * P.T := by
          have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / P.T)) hT
          rwa [div_mul_cancel₀ _ hT.ne'] at h2
        nlinarith
    have hper : Function.Periodic (deriv P.x0) ((n : ℝ) * P.T) :=
      Function.Periodic.int_mul hderivper n
    have hval : deriv P.x0 (t - (n : ℝ) * P.T) = deriv P.x0 t :=
      Function.Periodic.sub_eq hper t
    rw [← hval]
    simpa [Real.norm_eq_abs] using hK0 _ hn
  refine ⟨K, ?_, hK⟩
  have h0 := hK 0
  linarith [abs_nonneg (deriv P.x0 0)]

theorem periodic_weighted_proof : ∀ (P : EquationData) (ε : ℝ)
    (bm bp cm cp w θ : Function2),
    PhysicalGeometry P → ContDiff ℝ 1 P.x0 → 0 < ε →
    PeriodicClass P w → PeriodicDriftBound P bm bp →
    PeriodicWeight P ε bm bp cm cp θ → NegativeJumpOn P w univ →
    (∀ t : ℝ, 0 ≤ w (-1) t ∧ 0 ≤ w 1 t) →
    (∀ p ∈ leftOpen P.x0, linearOp ε bm cm w p.1 p.2 ≤ 0) →
    (∀ p ∈ rightOpen P.x0, linearOp ε bp cp w p.1 p.2 ≤ 0) →
    ∀ p ∈ closedStrip, 0 ≤ w p.1 p.2 := by
  intro P ε bm bp cm cp w θ hgeom hx0 hε hcls hdrift hweight hjump hbdy hm hp
  obtain ⟨M, hMnn, hbLb, hbRb⟩ := hdrift
  obtain ⟨m, hmpos, hmle⟩ := hweight.positive
  obtain ⟨K, hKnn, hKdx⟩ := hweight.spatial_bound
  obtain ⟨γ, hγpos, hcohL, hcohR⟩ := hweight.coercive
  have hjθ : ∀ t, interfaceJump P θ t ≤ 0 := hweight.jump
  have hθcls : PeriodicClass P θ := hweight.regular
  have hθpos : ∀ p ∈ closedStrip, 0 < θ p.1 p.2 := fun p hq =>
    lt_of_lt_of_le hmpos (hmle p hq)
  have hθneStrip : ∀ p ∈ closedStrip, θ p.1 p.2 ≠ 0 := fun p hq => (hθpos p hq).ne'
  obtain ⟨hx0diff, hx0derivcont⟩ := contDiff_one_iff_deriv.mp hx0
  have hx0d : ∀ t, HasDerivAt P.x0 (deriv P.x0 t) t := fun t => (hx0diff t).hasDerivAt
  obtain ⟨Kx, hKxnn, hKx⟩ :=
    periodic_deriv_bound hgeom.period_pos hgeom.interface_periodic hx0derivcont
  set bhatm : Function2 := fun x t => bm x t - 2 * ε * (dx θ x t / θ x t) with hbhatm
  set bhatp : Function2 := fun x t => bp x t - 2 * ε * (dx θ x t / θ x t) with hbhatp
  set chatm : Function2 := fun x t => -(linearOp ε bm cm θ x t) / θ x t with hchatm
  set chatp : Function2 := fun x t => -(linearOp ε bp cp θ x t) / θ x t with hchatp
  set coef : Function2 := fun _ _ => γ with hcoef
  have hMs : 0 ≤ M + 2 * ε * K / m := by positivity

  have hshiftL : ∀ q ∈ leftOpen P.x0, |bhatm q.1 q.2| ≤ M + 2 * ε * K / m := by
    intro q hq
    have hmem := leftOpen_subset_closedStrip hgeom hq
    have hθq : 0 < θ q.1 q.2 := hθpos q hmem
    have hdxq : |dx θ q.1 q.2| ≤ K := hKdx q (Or.inl hq)
    have hmq : m ≤ |θ q.1 q.2| := by rw [abs_of_pos hθq]; exact hmle q hmem
    have hratio : |dx θ q.1 q.2| / |θ q.1 q.2| ≤ K / m := by
      rw [div_le_iff₀ (abs_pos.mpr hθq.ne')]
      have h3 : K = K / m * m := by field_simp
      have h4 : K / m * m ≤ K / m * |θ q.1 q.2| :=
        mul_le_mul_of_nonneg_left hmq (by positivity)
      linarith
    have hval : |2 * ε * (dx θ q.1 q.2 / θ q.1 q.2)|
        = 2 * ε * (|dx θ q.1 q.2| / |θ q.1 q.2|) := by
      rw [abs_mul, abs_mul, abs_div]
      simp only [abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hε]
    have h2 : |2 * ε * (dx θ q.1 q.2 / θ q.1 q.2)| ≤ 2 * ε * K / m := by
      rw [hval]
      have h3 : 2 * ε * (|dx θ q.1 q.2| / |θ q.1 q.2|) ≤ 2 * ε * (K / m) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      have h4 : 2 * ε * (K / m) = 2 * ε * K / m := by ring
      linarith
    rw [hbhatm]
    calc |bm q.1 q.2 - 2 * ε * (dx θ q.1 q.2 / θ q.1 q.2)|
        ≤ |bm q.1 q.2| + |2 * ε * (dx θ q.1 q.2 / θ q.1 q.2)| := abs_sub _ _
      _ ≤ M + 2 * ε * K / m := by linarith [hbLb q hq]
  have hshiftR : ∀ q ∈ rightOpen P.x0, |bhatp q.1 q.2| ≤ M + 2 * ε * K / m := by
    intro q hq
    have hmem := rightOpen_subset_closedStrip hgeom hq
    have hθq : 0 < θ q.1 q.2 := hθpos q hmem
    have hdxq : |dx θ q.1 q.2| ≤ K := hKdx q (Or.inr hq)
    have hmq : m ≤ |θ q.1 q.2| := by rw [abs_of_pos hθq]; exact hmle q hmem
    have hratio : |dx θ q.1 q.2| / |θ q.1 q.2| ≤ K / m := by
      rw [div_le_iff₀ (abs_pos.mpr hθq.ne')]
      have h3 : K = K / m * m := by field_simp
      have h4 : K / m * m ≤ K / m * |θ q.1 q.2| :=
        mul_le_mul_of_nonneg_left hmq (by positivity)
      linarith
    have hval : |2 * ε * (dx θ q.1 q.2 / θ q.1 q.2)|
        = 2 * ε * (|dx θ q.1 q.2| / |θ q.1 q.2|) := by
      rw [abs_mul, abs_mul, abs_div]
      simp only [abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hε]
    have h2 : |2 * ε * (dx θ q.1 q.2 / θ q.1 q.2)| ≤ 2 * ε * K / m := by
      rw [hval]
      have h3 : 2 * ε * (|dx θ q.1 q.2| / |θ q.1 q.2|) ≤ 2 * ε * (K / m) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      have h4 : 2 * ε * (K / m) = 2 * ε * K / m := by ring
      linarith
    rw [hbhatp]
    calc |bp q.1 q.2 - 2 * ε * (dx θ q.1 q.2 / θ q.1 q.2)|
        ≤ |bp q.1 q.2| + |2 * ε * (dx θ q.1 q.2 / θ q.1 q.2)| := abs_sub _ _
      _ ≤ M + 2 * ε * K / m := by linarith [hbRb q hq]

  have hchatm_ge : ∀ q ∈ leftOpen P.x0, γ ≤ chatm q.1 q.2 := by
    intro q hq
    have hmem := leftOpen_subset_closedStrip hgeom hq
    have hθq : 0 < θ q.1 q.2 := hθpos q hmem
    rw [hchatm]
    refine (le_div_iff₀ hθq).mpr ?_
    have h := hcohL q hq
    linarith
  have hchatp_ge : ∀ q ∈ rightOpen P.x0, γ ≤ chatp q.1 q.2 := by
    intro q hq
    have hmem := rightOpen_subset_closedStrip hgeom hq
    have hθq : 0 < θ q.1 q.2 := hθpos q hmem
    rw [hchatp]
    refine (le_div_iff₀ hθq).mpr ?_
    have h := hcohR q hq
    linarith

  have hquoL : ∀ q ∈ leftOpen P.x0, linearOp ε bhatm chatm (quoF w θ) q.1 q.2 ≤ 0 := by
    intro q hq
    have hmem := leftOpen_subset_closedStrip hgeom hq
    have hθq : 0 < θ q.1 q.2 := hθpos q hmem
    have hid := linearOp_quoF (ε := ε) (w := w) (θ := θ) (b := bm) (c := cm)
      (isOpen_leftOpen hgeom.interface_continuous) hcls.parabolic_m hθcls.parabolic_m
      (fun p hp => hθneStrip p (leftOpen_subset_closedStrip hgeom hp)) hq
    have hsub : linearOp ε bhatm chatm (quoF w θ) q.1 q.2
        = linearOp ε (fun x t => bm x t - 2 * ε * (dx θ x t / θ x t))
            (fun x t => -(linearOp ε bm cm θ x t) / θ x t) (quoF w θ) q.1 q.2 := by
      rw [hbhatm, hchatm]
    rw [hsub]
    have h1 : θ q.1 q.2 * linearOp ε (fun x t => bm x t - 2 * ε * (dx θ x t / θ x t))
        (fun x t => -(linearOp ε bm cm θ x t) / θ x t) (quoF w θ) q.1 q.2 ≤ 0 := by
      rw [← hid]
      exact hm q hq
    by_contra hcon
    have hpos : 0 < linearOp ε (fun x t => bm x t - 2 * ε * (dx θ x t / θ x t))
        (fun x t => -(linearOp ε bm cm θ x t) / θ x t) (quoF w θ) q.1 q.2 := not_le.mp hcon
    nlinarith [mul_pos hθq hpos]
  have hquoR : ∀ q ∈ rightOpen P.x0, linearOp ε bhatp chatp (quoF w θ) q.1 q.2 ≤ 0 := by
    intro q hq
    have hmem := rightOpen_subset_closedStrip hgeom hq
    have hθq : 0 < θ q.1 q.2 := hθpos q hmem
    have hid := linearOp_quoF (ε := ε) (w := w) (θ := θ) (b := bp) (c := cp)
      (isOpen_rightOpen hgeom.interface_continuous) hcls.parabolic_p hθcls.parabolic_p
      (fun p hp => hθneStrip p (rightOpen_subset_closedStrip hgeom hp)) hq
    have hsub : linearOp ε bhatp chatp (quoF w θ) q.1 q.2
        = linearOp ε (fun x t => bp x t - 2 * ε * (dx θ x t / θ x t))
            (fun x t => -(linearOp ε bp cp θ x t) / θ x t) (quoF w θ) q.1 q.2 := by
      rw [hbhatp, hchatp]
    rw [hsub]
    have h1 : θ q.1 q.2 * linearOp ε (fun x t => bp x t - 2 * ε * (dx θ x t / θ x t))
        (fun x t => -(linearOp ε bp cp θ x t) / θ x t) (quoF w θ) q.1 q.2 ≤ 0 := by
      rw [← hid]
      exact hp q hq
    by_contra hcon
    have hpos : 0 < linearOp ε (fun x t => bp x t - 2 * ε * (dx θ x t / θ x t))
        (fun x t => -(linearOp ε bp cp θ x t) / θ x t) (quoF w θ) q.1 q.2 := not_le.mp hcon
    nlinarith [mul_pos hθq hpos]

  have hredL : ∀ q ∈ leftOpen P.x0,
      |mergeL P bhatm bhatp q.1 q.2| ≤ M + 2 * ε * K / m ∧
        γ ≤ coef q.1 q.2 ∧ coef q.1 q.2 ≤ γ := by
    intro q hq
    refine ⟨?_, ?_, ?_⟩
    · rw [mergeL_left hq]; exact hshiftL q hq
    · simp [hcoef]
    · simp [hcoef]
  have hredR : ∀ q ∈ rightOpen P.x0,
      |mergeL P bhatm bhatp q.1 q.2| ≤ M + 2 * ε * K / m ∧
        γ ≤ coef q.1 q.2 ∧ coef q.1 q.2 ≤ γ := by
    intro q hq
    refine ⟨?_, ?_, ?_⟩
    · rw [mergeL_right hq]; exact hshiftR q hq
    · simp [hcoef]
    · simp [hcoef]

  have heqL : ∀ q ∈ leftOpen P.x0, quoF w θ q.1 q.2 < 0 →
      linearOp ε (mergeL P bhatm bhatp) coef (quoF w θ) q.1 q.2 ≤ 0 := by
    intro q hq hqneg
    have hmem := leftOpen_subset_closedStrip hgeom hq
    have hθq : 0 < θ q.1 q.2 := hθpos q hmem
    have hqle := hquoL q hq
    have hcge := hchatm_ge q hq
    have hb_eq : linearOp ε (mergeL P bhatm bhatp) chatm (quoF w θ) q.1 q.2
        = linearOp ε bhatm chatm (quoF w θ) q.1 q.2 :=
      linearOp_congr_b (mergeL_eventuallyEq_left hgeom.interface_continuous hq)
    have hstep : linearOp ε (mergeL P bhatm bhatp) coef (quoF w θ) q.1 q.2
        = linearOp ε (mergeL P bhatm bhatp) chatm (quoF w θ) q.1 q.2
          - (γ - chatm q.1 q.2) * quoF w θ q.1 q.2 := by
      rw [hcoef]
      simp only [linearOp]
      ring
    rw [hstep, hb_eq]
    have hfin : 0 ≤ (γ - chatm q.1 q.2) * quoF w θ q.1 q.2 :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) hqneg.le
    linarith
  have heqR : ∀ q ∈ rightOpen P.x0, quoF w θ q.1 q.2 < 0 →
      linearOp ε (mergeL P bhatm bhatp) coef (quoF w θ) q.1 q.2 ≤ 0 := by
    intro q hq hqneg
    have hmem := rightOpen_subset_closedStrip hgeom hq
    have hθq : 0 < θ q.1 q.2 := hθpos q hmem
    have hqle := hquoR q hq
    have hcge := hchatp_ge q hq
    have hb_eq : linearOp ε (mergeL P bhatm bhatp) chatp (quoF w θ) q.1 q.2
        = linearOp ε bhatp chatp (quoF w θ) q.1 q.2 :=
      linearOp_congr_b (mergeL_eventuallyEq_right hgeom.interface_continuous hq)
    have hstep : linearOp ε (mergeL P bhatm bhatp) coef (quoF w θ) q.1 q.2
        = linearOp ε (mergeL P bhatm bhatp) chatp (quoF w θ) q.1 q.2
          - (γ - chatp q.1 q.2) * quoF w θ q.1 q.2 := by
      rw [hcoef]
      simp only [linearOp]
      ring
    rw [hstep, hb_eq]
    have hfin : 0 ≤ (γ - chatp q.1 q.2) * quoF w θ q.1 q.2 :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) hqneg.le
    linarith

  have hbdy' : ∀ t : ℝ, 0 ≤ quoF w θ (-1) t ∧ 0 ≤ quoF w θ 1 t := by
    intro t
    have h1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    have h2 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    have hm1 : 0 < θ (-1) t := hθpos (-1, t) (mem_closedStrip_iff.mpr h1)
    have hp1 : 0 < θ 1 t := hθpos (1, t) (mem_closedStrip_iff.mpr h2)
    obtain ⟨ha, hb⟩ := hbdy t
    exact ⟨div_nonneg ha hm1.le, div_nonneg hb hp1.le⟩
  have hcls' : PeriodicClass P (quoF w θ) := periodicClass_quo hgeom hcls hθcls hθpos
  have hjump' : NegativeJumpOn P (quoF w θ) univ :=
    negativeJumpOn_quo hcls.traces hgeom hθcls hθpos hjump hjθ
  have hall := periodic_min_principle (P := P) (ε := ε) (γ := γ) (N := γ)
    (M := M + 2 * ε * K / m) (K := Kx) (κ := 1)
    (b := mergeL P bhatm bhatp) (c := coef) (w := quoF w θ)
    hε hγpos le_rfl hMs one_pos hKxnn hgeom.period_pos hgeom.interface_periodic
    hgeom.interface_continuous hx0d hKx hgeom.interface_inside hredL hredR hcls' hbdy'
    hjump' heqL heqR
  intro p hpc
  have hp' := hall p hpc
  have hθp : 0 < θ p.1 p.2 := hθpos p hpc
  have hwval : w p.1 p.2 = quoF w θ p.1 p.2 * θ p.1 p.2 :=
    (div_mul_cancel₀ (w p.1 p.2) hθp.ne').symm
  rw [hwval]
  exact mul_nonneg hp' hθp.le

end Rev126ReviewPlanD4
