import SingularPerturbation.Rev127D4Core

set_option autoImplicit false
open Set Filter
open scoped Topology intervalIntegral ContDiff
open DiplomPhysical
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularData

namespace Rev126ReviewPlanD4

noncomputable def dampFac (τ lam t : ℝ) : ℝ := Real.exp (-(lam * (t - τ)))

noncomputable def scaleFun (τ lam : ℝ) (w : Function2) : Function2 :=
  fun x t => dampFac τ lam t * w x t

theorem dampFac_pos (τ lam t : ℝ) : 0 < dampFac τ lam t := Real.exp_pos _

theorem hasDerivAt_dampFac (τ lam t : ℝ) :
    HasDerivAt (dampFac τ lam) (-(lam * dampFac τ lam t)) t := by
  have hinner : HasDerivAt (fun s : ℝ => -(lam * (s - τ))) (-lam) t := by
    have h1 : HasDerivAt (fun s : ℝ => s - τ) (1 : ℝ) t := (hasDerivAt_id t).sub_const τ
    have h2 : HasDerivAt (fun s : ℝ => lam * (s - τ)) (lam * 1) t := h1.const_mul lam
    have h3 : HasDerivAt (fun s : ℝ => -(lam * (s - τ))) (-(lam * 1)) t := h2.neg
    simpa using h3
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(lam * (s - τ))))
      (Real.exp (-(lam * (t - τ))) * (-lam)) t := hinner.exp
  have hval : Real.exp (-(lam * (t - τ))) * (-lam) = -(lam * dampFac τ lam t) := by
    rw [dampFac]; ring
  rw [hval] at hexp
  exact hexp

theorem continuous_dampFac (τ lam : ℝ) : Continuous (fun p : ℝ × ℝ => dampFac τ lam p.2) := by
  have hinner : Continuous (fun p : ℝ × ℝ => -(lam * (p.2 - τ))) := by fun_prop
  exact Real.continuous_exp.comp hinner

theorem scaleFun_dx {τ lam : ℝ} {w : Function2} {y t : ℝ}
    (hw : DifferentiableAt ℝ (fun z => w z t) y) :
    dx (scaleFun τ lam w) y t = dampFac τ lam t * dx w y t := by
  have h := (hw.hasDerivAt).const_mul (dampFac τ lam t)
  have hval : HasDerivAt (fun z => dampFac τ lam t * w z t)
      (dampFac τ lam t * dx w y t) y := h
  exact hval.deriv

theorem scaleFun_hasDerivAt_dx {τ lam : ℝ} {w : Function2} {p : ℝ × ℝ}
    (hw : HasDerivAt (fun z => w z p.2) (dx w p.1 p.2) p.1) :
    HasDerivAt (fun z => scaleFun τ lam w z p.2) (dx (scaleFun τ lam w) p.1 p.2) p.1 := by
  have h := hw.const_mul (dampFac τ lam p.2)
  have hv : dx (scaleFun τ lam w) p.1 p.2 = dampFac τ lam p.2 * dx w p.1 p.2 :=
    scaleFun_dx hw.differentiableAt
  rw [hv]
  simpa [scaleFun] using h

theorem scaleFun_dxx {τ lam : ℝ} {w : Function2} {p : ℝ × ℝ}
    (hdx : ∀ᶠ z in 𝓝 p.1, HasDerivAt (fun z' => w z' p.2) (dx w z p.2) z)
    (hw2 : HasDerivAt (fun z => dx w z p.2) (dxx w p.1 p.2) p.1) :
    dxx (scaleFun τ lam w) p.1 p.2 = dampFac τ lam p.2 * dxx w p.1 p.2 := by
  have hev : (fun z => dx (scaleFun τ lam w) z p.2)
      =ᶠ[𝓝 p.1] (fun z => dampFac τ lam p.2 * dx w z p.2) := by
    filter_upwards [hdx] with z hz
    exact scaleFun_dx hz.differentiableAt
  have hD : HasDerivAt (fun z => dampFac τ lam p.2 * dx w z p.2)
      (dampFac τ lam p.2 * dxx w p.1 p.2) p.1 := hw2.const_mul _
  rw [show dxx (scaleFun τ lam w) p.1 p.2
      = deriv (fun z => dx (scaleFun τ lam w) z p.2) p.1 from rfl, hev.deriv_eq]
  exact hD.deriv

theorem scaleFun_hasDerivAt_dt {τ lam : ℝ} {w : Function2} {p : ℝ × ℝ}
    (hw : HasDerivAt (fun s => w p.1 s) (dt w p.1 p.2) p.2) :
    HasDerivAt (fun s => scaleFun τ lam w p.1 s) (dt (scaleFun τ lam w) p.1 p.2) p.2 := by
  have h := (hasDerivAt_dampFac τ lam p.2).mul hw
  have hv : dt (scaleFun τ lam w) p.1 p.2
      = -(lam * dampFac τ lam p.2) * w p.1 p.2 + dampFac τ lam p.2 * dt w p.1 p.2 := by
    show deriv (fun s => dampFac τ lam s * w p.1 s) p.2 = _
    exact h.deriv
  rw [hv]
  exact h

theorem scaleFun_dt_val {τ lam : ℝ} {w : Function2} {p : ℝ × ℝ}
    (hw : HasDerivAt (fun s => w p.1 s) (dt w p.1 p.2) p.2) :
    dt (scaleFun τ lam w) p.1 p.2
      = dampFac τ lam p.2 * (dt w p.1 p.2 - lam * w p.1 p.2) := by
  have h := (hasDerivAt_dampFac τ lam p.2).mul hw
  have hv : deriv (dampFac τ lam * fun s => w p.1 s) p.2
      = dampFac τ lam p.2 * (dt w p.1 p.2 - lam * w p.1 p.2) := by
    rw [h.deriv]; ring
  show deriv (fun s => scaleFun τ lam w p.1 s) p.2 = _
  exact hv

theorem linearOp_scaleFun {ε τ lam : ℝ} {b c w : Function2} {p : ℝ × ℝ}
    (hdx : dx (scaleFun τ lam w) p.1 p.2 = dampFac τ lam p.2 * dx w p.1 p.2)
    (hdxx : dxx (scaleFun τ lam w) p.1 p.2 = dampFac τ lam p.2 * dxx w p.1 p.2)
    (hdt : dt (scaleFun τ lam w) p.1 p.2
      = dampFac τ lam p.2 * (dt w p.1 p.2 - lam * w p.1 p.2)) :
    linearOp ε b c (scaleFun τ lam w) p.1 p.2
      = dampFac τ lam p.2 * linearOp ε b (fun x t => c x t - ε * lam) w p.1 p.2 := by
  simp only [linearOp] at *
  rw [hdx, hdxx, hdt]
  have hv : scaleFun τ lam w p.1 p.2 = dampFac τ lam p.2 * w p.1 p.2 := rfl
  rw [hv]
  ring

theorem continuousOn_scaleFun {τ lam : ℝ} {w : Function2} {S : Set (ℝ × ℝ)}
    (hw : ContinuousOn (Function.uncurry w) S) :
    ContinuousOn (Function.uncurry (scaleFun τ lam w)) S := by
  have hf : Continuous (fun p : ℝ × ℝ => dampFac τ lam p.2) := continuous_dampFac τ lam
  have hw' : ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) S := hw
  have h : ContinuousOn (fun p : ℝ × ℝ => dampFac τ lam p.2 * w p.1 p.2) S :=
    hf.continuousOn.mul hw'
  have hgoal : (fun p : ℝ × ℝ => dampFac τ lam p.2 * w p.1 p.2)
      = Function.uncurry (scaleFun τ lam w) := rfl
  rw [hgoal] at h
  exact h

theorem hasDerivAt_scaleFun_dx {τ lam : ℝ} {w : Function2} {p : ℝ × ℝ}
    (hw : HasDerivAt (fun z => w z p.2) (dx w p.1 p.2) p.1) :
    HasDerivAt (fun z => scaleFun τ lam w z p.2) (dx (scaleFun τ lam w) p.1 p.2) p.1 :=
  scaleFun_hasDerivAt_dx hw

theorem spatialC1On_scaleFun {τ lam : ℝ} {w : Function2} {S : Set (ℝ × ℝ)}
    (hw : SpatialC1On w S) : SpatialC1On (scaleFun τ lam w) S where
  continuous := continuousOn_scaleFun hw.continuous
  has_dx := by
    intro p hp
    exact scaleFun_hasDerivAt_dx (hw.has_dx p hp)
  continuous_dx := by
    intro p0 hp0
    have hf : ContinuousOn (fun p : ℝ × ℝ => dampFac τ lam p.2) S :=
      (continuous_dampFac τ lam).continuousOn
    have hmul := hf.mul hw.continuous_dx
    refine ContinuousWithinAt.congr_of_eventuallyEq_of_mem (hmul p0 hp0) ?_ hp0
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact scaleFun_dx (hw.has_dx p hp).differentiableAt

theorem parabolicC21On_scaleFun {τ lam : ℝ} {w : Function2} {S : Set (ℝ × ℝ)}
    (hS : IsOpen S) (hw : ParabolicC21On w S) : ParabolicC21On (scaleFun τ lam w) S := by
  have hnb : ∀ {p : ℝ × ℝ}, p ∈ S → {x : ℝ | (x, p.2) ∈ S} ∈ 𝓝 p.1 := by
    intro p hp
    have hcont : Continuous fun x : ℝ => (x, p.2) := continuous_id.prodMk continuous_const
    exact (hcont.continuousAt (x := p.1)).preimage_mem_nhds (hS.mem_nhds hp)
  have hf : ContinuousOn (fun p : ℝ × ℝ => dampFac τ lam p.2) S :=
    (continuous_dampFac τ lam).continuousOn
  refine
    { toSpatialC1On := spatialC1On_scaleFun hw.toSpatialC1On
      has_dxx := ?_
      has_dt := ?_
      continuous_dxx := ?_
      continuous_dt := ?_ }
  · intro p hp
    have hdxnear : ∀ᶠ z in 𝓝 p.1, HasDerivAt (fun z' => w z' p.2) (dx w z p.2) z := by
      filter_upwards [hnb hp] with z hz
      exact hw.has_dx (z, p.2) hz
    have hcons : HasDerivAt (fun z => dampFac τ lam p.2 * dx w z p.2)
        (dampFac τ lam p.2 * dxx w p.1 p.2) p.1 := (hw.has_dxx p hp).const_mul _
    have hev : (fun z => dx (scaleFun τ lam w) z p.2)
        =ᶠ[𝓝 p.1] (fun z => dampFac τ lam p.2 * dx w z p.2) := by
      filter_upwards [hdxnear] with z hz
      exact scaleFun_dx hz.differentiableAt
    have hv2 : dxx (scaleFun τ lam w) p.1 p.2 = dampFac τ lam p.2 * dxx w p.1 p.2 :=
      scaleFun_dxx hdxnear (hw.has_dxx p hp)
    rw [hv2]
    exact hcons.congr_of_eventuallyEq hev
  · intro p hp
    exact scaleFun_hasDerivAt_dt (hw.has_dt p hp)
  · intro p0 hp0
    have hval : (fun p : ℝ × ℝ => dxx (scaleFun τ lam w) p.1 p.2)
        =ᶠ[𝓝[S] p0] (fun p : ℝ × ℝ => dampFac τ lam p.2 * dxx w p.1 p.2) := by
      filter_upwards [self_mem_nhdsWithin] with p hp
      have hnear : ∀ᶠ z in 𝓝 p.1, HasDerivAt (fun z' => w z' p.2) (dx w z p.2) z := by
        filter_upwards [hnb hp] with z hz
        exact hw.has_dx (z, p.2) hz
      exact scaleFun_dxx hnear (hw.has_dxx p hp)
    have hcont : ContinuousOn (fun p : ℝ × ℝ => dampFac τ lam p.2 * dxx w p.1 p.2) S :=
      hf.mul hw.continuous_dxx
    exact ContinuousWithinAt.congr_of_eventuallyEq_of_mem (hcont p0 hp0) hval hp0
  · intro p0 hp0
    have hthird : ContinuousOn
        (fun p : ℝ × ℝ => dampFac τ lam p.2 * (dt w p.1 p.2 - lam * w p.1 p.2)) S :=
      hf.mul (hw.continuous_dt.sub (hw.continuous.const_mul lam))
    have hval : (fun p : ℝ × ℝ => dt (scaleFun τ lam w) p.1 p.2)
        =ᶠ[𝓝[S] p0]
          (fun p : ℝ × ℝ => dampFac τ lam p.2 * (dt w p.1 p.2 - lam * w p.1 p.2)) := by
      filter_upwards [self_mem_nhdsWithin] with p hp
      exact scaleFun_dt_val (hw.has_dt p hp)
    exact ContinuousWithinAt.congr_of_eventuallyEq_of_mem (hthird p0 hp0) hval hp0

theorem futureTraces_scaleFun {P : EquationData} {τ lam : ℝ} {w : Function2}
    (hw : FutureTraces P τ w) : FutureTraces P τ (scaleFun τ lam w) where
  left := by
    intro t ht
    have hbase := hw.left t ht
    have h := hbase.const_mul (dampFac τ lam t)
    have hv : HasDerivWithinAt (fun x => scaleFun τ lam w x t)
        (dampFac τ lam t * derivWithin (fun x => w x t) (Iio (P.x0 t)) (P.x0 t))
        (Iio (P.x0 t)) (P.x0 t) := by
      simpa [scaleFun, mul_comm] using h
    show HasDerivWithinAt (fun x => scaleFun τ lam w x t)
      (derivWithin (fun x => scaleFun τ lam w x t) (Iio (P.x0 t)) (P.x0 t))
      (Iio (P.x0 t)) (P.x0 t)
    rw [hv.derivWithin (uniqueDiffWithinAt_Iio _)]
    exact hv
  right := by
    intro t ht
    have hbase := hw.right t ht
    have h := hbase.const_mul (dampFac τ lam t)
    have hv : HasDerivWithinAt (fun x => scaleFun τ lam w x t)
        (dampFac τ lam t * derivWithin (fun x => w x t) (Ioi (P.x0 t)) (P.x0 t))
        (Ioi (P.x0 t)) (P.x0 t) := by
      simpa [scaleFun, mul_comm] using h
    show HasDerivWithinAt (fun x => scaleFun τ lam w x t)
      (derivWithin (fun x => scaleFun τ lam w x t) (Ioi (P.x0 t)) (P.x0 t))
      (Ioi (P.x0 t)) (P.x0 t)
    rw [hv.derivWithin (uniqueDiffWithinAt_Ioi _)]
    exact hv

theorem ibClass_scaleFun {P : EquationData} {τ lam : ℝ} {w : Function2}
    (hx : Continuous P.x0) (hw : IBClass P τ w) : IBClass P τ (scaleFun τ lam w) where
  continuous := continuousOn_scaleFun hw.continuous
  parabolic_m := parabolicC21On_scaleFun ((isOpen_leftOpen hx).inter (isOpen_futureOpen τ))
    hw.parabolic_m
  parabolic_p := parabolicC21On_scaleFun ((isOpen_rightOpen hx).inter (isOpen_futureOpen τ))
    hw.parabolic_p
  traces := futureTraces_scaleFun hw.traces

theorem interfaceJump_scaleFun {P : EquationData} {τ lam t : ℝ} {w : Function2}
    (hL : HasDerivWithinAt (fun x => w x t)
      (derivWithin (fun x => w x t) (Iio (P.x0 t)) (P.x0 t)) (Iio (P.x0 t)) (P.x0 t))
    (hR : HasDerivWithinAt (fun x => w x t)
      (derivWithin (fun x => w x t) (Ioi (P.x0 t)) (P.x0 t)) (Ioi (P.x0 t)) (P.x0 t)) :
    interfaceJump P (scaleFun τ lam w) t = dampFac τ lam t * interfaceJump P w t := by
  have h1 : derivWithin (fun x => scaleFun τ lam w x t) (Iio (P.x0 t)) (P.x0 t)
      = dampFac τ lam t * derivWithin (fun x => w x t) (Iio (P.x0 t)) (P.x0 t) := by
    have hv : HasDerivWithinAt (fun x => scaleFun τ lam w x t)
        (dampFac τ lam t * derivWithin (fun x => w x t) (Iio (P.x0 t)) (P.x0 t))
        (Iio (P.x0 t)) (P.x0 t) := by
      have := hL.const_mul (dampFac τ lam t)
      simpa [scaleFun, mul_comm] using this
    exact hv.derivWithin (uniqueDiffWithinAt_Iio _)
  have h2 : derivWithin (fun x => scaleFun τ lam w x t) (Ioi (P.x0 t)) (P.x0 t)
      = dampFac τ lam t * derivWithin (fun x => w x t) (Ioi (P.x0 t)) (P.x0 t) := by
    have hv : HasDerivWithinAt (fun x => scaleFun τ lam w x t)
        (dampFac τ lam t * derivWithin (fun x => w x t) (Ioi (P.x0 t)) (P.x0 t))
        (Ioi (P.x0 t)) (P.x0 t) := by
      have := hR.const_mul (dampFac τ lam t)
      simpa [scaleFun, mul_comm] using this
    exact hv.derivWithin (uniqueDiffWithinAt_Ioi _)
  unfold interfaceJump
  rw [h1, h2]
  ring

theorem negativeJumpOn_scaleFun {P : EquationData} {τ lam : ℝ} {w : Function2}
    (h : NegativeJumpOn P w (Ioi τ)) (htr : FutureTraces P τ w) :
    NegativeJumpOn P (scaleFun τ lam w) (Ioi τ) := by
  intro t ht hneg
  have hfac : 0 < dampFac τ lam t := dampFac_pos τ lam t
  have hwneg : w (P.x0 t) t < 0 := by
    by_contra hle
    have hle : 0 ≤ w (P.x0 t) t := not_lt.mp hle
    have hneg' : dampFac τ lam t * w (P.x0 t) t < 0 := hneg
    have : 0 ≤ dampFac τ lam t * w (P.x0 t) t := mul_nonneg hfac.le hle
    linarith
  have hle := h t ht hwneg
  rw [interfaceJump_scaleFun (htr.left t ht) (htr.right t ht)]
  nlinarith

theorem dampFac_self (τ lam : ℝ) : dampFac τ lam τ = 1 := by
  simp [dampFac]

theorem linearOp_scaleFun_of_parabolic {ε τ lam : ℝ} {b c w : Function2} {S : Set (ℝ × ℝ)}
    {q : ℝ × ℝ} (hS : IsOpen S) (hq : q ∈ S) (hw : ParabolicC21On w S) :
    linearOp ε b c (scaleFun τ lam w) q.1 q.2
      = dampFac τ lam q.2 * linearOp ε b (fun x t => c x t - ε * lam) w q.1 q.2 := by
  have hnb : ∀ᶠ z in 𝓝 q.1, (z, q.2) ∈ S := by
    have hcont : Continuous fun x : ℝ => (x, q.2) := continuous_id.prodMk continuous_const
    exact (hcont.continuousAt (x := q.1)).preimage_mem_nhds (hS.mem_nhds hq)
  have hdxnear : ∀ᶠ z in 𝓝 q.1, HasDerivAt (fun z' => w z' q.2) (dx w z q.2) z := by
    filter_upwards [hnb] with z hz
    exact hw.has_dx (z, q.2) hz
  have hdx : dx (scaleFun τ lam w) q.1 q.2 = dampFac τ lam q.2 * dx w q.1 q.2 :=
    scaleFun_dx (hw.has_dx q hq).differentiableAt
  have hdxx : dxx (scaleFun τ lam w) q.1 q.2 = dampFac τ lam q.2 * dxx w q.1 q.2 :=
    scaleFun_dxx hdxnear (hw.has_dxx q hq)
  have hdt : dt (scaleFun τ lam w) q.1 q.2
      = dampFac τ lam q.2 * (dt w q.1 q.2 - lam * w q.1 q.2) :=
    scaleFun_dt_val (hw.has_dt q hq)
  exact linearOp_scaleFun hdx hdxx hdt

theorem linearOp_scaleFun_add {ε τ lam : ℝ} {b c w : Function2} {S : Set (ℝ × ℝ)}
    {q : ℝ × ℝ} (hS : IsOpen S) (hq : q ∈ S) (hw : ParabolicC21On w S) :
    linearOp ε b (fun x t => c x t + ε * lam) (scaleFun τ lam w) q.1 q.2
      = dampFac τ lam q.2 * linearOp ε b c w q.1 q.2 := by
  have h := linearOp_scaleFun_of_parabolic (S := S) (τ := τ) (lam := lam) (ε := ε) (b := b)
    (c := fun x t => c x t + ε * lam) (w := w) hS hq hw
  have hfun : (fun x t : ℝ => (fun x t => c x t + ε * lam) x t - ε * lam) = c := by
    funext x t; ring
  rw [hfun] at h
  exact h

end Rev126ReviewPlanD4
