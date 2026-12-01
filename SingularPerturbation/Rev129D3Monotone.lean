import SingularPerturbation.Rev129D3Lip

set_option autoImplicit false

namespace Rev129PeriodicTransmission

open MeasureTheory Set Filter DiplomPhysical DiplomPhysical.Pullback.FirstJet
  DiplomPhysical.Pullback.RegularData Rev126ReviewPlanD4
open scoped Topology Interval ContDiff Classical

private lemma parabolicC21On_mono {u : Field} {S T : Set (ℝ × ℝ)}
    (hTS : T ⊆ S) (hu : ParabolicC21On u S) : ParabolicC21On u T where
  continuous := hu.continuous.mono hTS
  has_dx p hp := hu.has_dx p (hTS hp)
  continuous_dx := hu.continuous_dx.mono hTS
  has_dxx p hp := hu.has_dxx p (hTS hp)
  has_dt p hp := hu.has_dt p (hTS hp)
  continuous_dxx := hu.continuous_dxx.mono hTS
  continuous_dt := hu.continuous_dt.mono hTS

lemma periodicClass_of_linPeriodic {P : EquationData} {bm bp hm hp : Field} {lam : ℝ} {u : Field}
    (hgeom : PhysicalGeometry P) (hu : LinPeriodic P bm bp hm hp lam u) :
    PeriodicClass P u ∧ ∀ t : ℝ, interfaceJump P u t = 0 := by
  have htr : ∀ t : ℝ,
      HasDerivWithinAt (fun x => u x t) (dx u (P.x0 t) t) (Iio (P.x0 t)) (P.x0 t) ∧
      HasDerivWithinAt (fun x => u x t) (dx u (P.x0 t) t) (Ioi (P.x0 t)) (P.x0 t) := fun t => by
    have hp_open : (P.x0 t, t) ∈ openStrip := ⟨hgeom.interface_inside t, mem_univ t⟩
    have hd := hu.spatial.has_dx (P.x0 t, t) hp_open
    exact ⟨hd.hasDerivWithinAt, hd.hasDerivWithinAt⟩
  have hderiv_l : ∀ t : ℝ, derivWithin (fun x => u x t) (Iio (P.x0 t)) (P.x0 t) = dx u (P.x0 t) t :=
    fun t => (htr t).1.derivWithin (uniqueDiffWithinAt_Iio (P.x0 t))
  have hderiv_r : ∀ t : ℝ, derivWithin (fun x => u x t) (Ioi (P.x0 t)) (P.x0 t) = dx u (P.x0 t) t :=
    fun t => (htr t).2.derivWithin (uniqueDiffWithinAt_Ioi (P.x0 t))
  refine ⟨⟨hu.continuous, hu.parabolic_m, hu.parabolic_p, ⟨fun t => ?_, fun t => ?_⟩, hu.periodic⟩,
    fun t => by dsimp [interfaceJump]; rw [hderiv_r t, hderiv_l t, sub_self]⟩
  · simpa [hderiv_l t] using (htr t).1
  · simpa [hderiv_r t] using (htr t).2

lemma periodicClass_of_barrier {P : EquationData} {ε : ℝ} {α β : Field}
    (hb : OrderedBarrierPair P ε α β) :
    PeriodicClass P α ∧ PeriodicClass P β :=
  ⟨⟨hb.continuous_lower, parabolicC21On_mono subset_union_left hb.parabolic_lower,
      parabolicC21On_mono subset_union_right hb.parabolic_lower, hb.traces_lower, hb.periodic_lower⟩,
   ⟨hb.continuous_upper, parabolicC21On_mono subset_union_left hb.parabolic_upper,
      parabolicC21On_mono subset_union_right hb.parabolic_upper, hb.traces_upper, hb.periodic_upper⟩⟩

lemma periodicClass_sub {P : EquationData} {f g : Field}
    (hgeom : PhysicalGeometry P) (hf : PeriodicClass P f) (hg : PeriodicClass P g) :
    PeriodicClass P (fun x t => f x t - g x t) ∧
      ∀ t : ℝ, interfaceJump P (fun x t => f x t - g x t) t =
        interfaceJump P f t - interfaceJump P g t := by
  let w : Field := fun x t => f x t - g x t
  have h_open_sub : ∀ {S : Set (ℝ × ℝ)}, IsOpen S → S ⊆ openStrip →
      ParabolicC21On f S → ParabolicC21On g S →
      ParabolicC21On w S ∧
      (∀ p ∈ S, dx w p.1 p.2 = dx f p.1 p.2 - dx g p.1 p.2) ∧
      (∀ p ∈ S, dxx w p.1 p.2 = dxx f p.1 p.2 - dxx g p.1 p.2) ∧
      (∀ p ∈ S, dt w p.1 p.2 = dt f p.1 p.2 - dt g p.1 p.2) := by
    intro S hS_open hS_sub hpf hpg
    have hS_strip : S ⊆ closedStrip := fun _ hp => ⟨⟨(hS_sub hp).1.1.le, (hS_sub hp).1.2.le⟩, mem_univ _⟩
    have hdx_at : ∀ p ∈ S, HasDerivAt (fun x => w x p.2) (dx f p.1 p.2 - dx g p.1 p.2) p.1 :=
      fun p hp => (hpf.has_dx p hp).sub (hpg.has_dx p hp)
    have hdx_eq : ∀ p ∈ S, dx w p.1 p.2 = dx f p.1 p.2 - dx g p.1 p.2 :=
      fun p hp => (hdx_at p hp).deriv
    have hdxx_at : ∀ p ∈ S, HasDerivAt (fun x => dx w x p.2) (dxx f p.1 p.2 - dxx g p.1 p.2) p.1 := by
      intro p hp
      obtain ⟨ρ, hρ_pos, hball⟩ := Metric.isOpen_iff.mp hS_open p hp
      refine ((hpf.has_dxx p hp).sub (hpg.has_dxx p hp)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ : p.1 ∈ Ioo (p.1 - ρ) (p.1 + ρ))] with x hx
      have hq : (x, p.2) ∈ Metric.ball p ρ := by
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
        exact max_lt (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]) hρ_pos
      exact hdx_eq (x, p.2) (hball hq)
    have hdxx_eq : ∀ p ∈ S, dxx w p.1 p.2 = dxx f p.1 p.2 - dxx g p.1 p.2 :=
      fun p hp => (hdxx_at p hp).deriv
    have hdt_at : ∀ p ∈ S, HasDerivAt (fun t => w p.1 t) (dt f p.1 p.2 - dt g p.1 p.2) p.2 :=
      fun p hp => (hpf.has_dt p hp).sub (hpg.has_dt p hp)
    have hdt_eq : ∀ p ∈ S, dt w p.1 p.2 = dt f p.1 p.2 - dt g p.1 p.2 :=
      fun p hp => (hdt_at p hp).deriv
    refine ⟨⟨⟨(hf.continuous.mono hS_strip).sub (hg.continuous.mono hS_strip),
        fun p hp => (hdx_at p hp).congr_deriv (hdx_eq p hp).symm,
        (hpf.continuous_dx.sub hpg.continuous_dx).congr fun p hp => hdx_eq p hp⟩,
        fun p hp => (hdxx_at p hp).congr_deriv (hdxx_eq p hp).symm,
        fun p hp => (hdt_at p hp).congr_deriv (hdt_eq p hp).symm,
        (hpf.continuous_dxx.sub hpg.continuous_dxx).congr fun p hp => hdxx_eq p hp,
        (hpf.continuous_dt.sub hpg.continuous_dt).congr fun p hp => hdt_eq p hp⟩,
      hdx_eq, hdxx_eq, hdt_eq⟩
  have hpm := (h_open_sub (leftOpen_isOpen hgeom) (leftOpen_subset_openStrip hgeom)
    hf.parabolic_m hg.parabolic_m).1
  have hpp := (h_open_sub (rightOpen_isOpen hgeom) (rightOpen_subset_openStrip hgeom)
    hf.parabolic_p hg.parabolic_p).1
  have h_tr_l : ∀ t, HasDerivWithinAt (fun x => w x t)
      (derivWithin (fun x => f x t) (Iio (P.x0 t)) (P.x0 t) -
       derivWithin (fun x => g x t) (Iio (P.x0 t)) (P.x0 t)) (Iio (P.x0 t)) (P.x0 t) :=
    fun t => (hf.traces.left t).sub (hg.traces.left t)
  have h_tr_r : ∀ t, HasDerivWithinAt (fun x => w x t)
      (derivWithin (fun x => f x t) (Ioi (P.x0 t)) (P.x0 t) -
       derivWithin (fun x => g x t) (Ioi (P.x0 t)) (P.x0 t)) (Ioi (P.x0 t)) (P.x0 t) :=
    fun t => (hf.traces.right t).sub (hg.traces.right t)
  have hdl : ∀ t, derivWithin (fun x => w x t) (Iio (P.x0 t)) (P.x0 t) =
      derivWithin (fun x => f x t) (Iio (P.x0 t)) (P.x0 t) -
      derivWithin (fun x => g x t) (Iio (P.x0 t)) (P.x0 t) :=
    fun t => (h_tr_l t).derivWithin (uniqueDiffWithinAt_Iio (P.x0 t))
  have hdr : ∀ t, derivWithin (fun x => w x t) (Ioi (P.x0 t)) (P.x0 t) =
      derivWithin (fun x => f x t) (Ioi (P.x0 t)) (P.x0 t) -
      derivWithin (fun x => g x t) (Ioi (P.x0 t)) (P.x0 t) :=
    fun t => (h_tr_r t).derivWithin (uniqueDiffWithinAt_Ioi (P.x0 t))
  refine ⟨⟨hf.continuous.sub hg.continuous, hpm, hpp,
      ⟨fun t => by change HasDerivWithinAt (fun x => w x t) _ _ _; rw [hdl t]; exact h_tr_l t,
       fun t => by change HasDerivWithinAt (fun x => w x t) _ _ _; rw [hdr t]; exact h_tr_r t⟩,
      fun x hx t => by rw [hf.periodic x hx t, hg.periodic x hx t]⟩,
    fun t => by unfold interfaceJump; change derivWithin (fun x => w x t) _ _ - derivWithin (fun x => w x t) _ _ = _; rw [hdr t, hdl t]; ring⟩

private lemma linearOp_sub_on_open {S : Set (ℝ × ℝ)} (hS_open : IsOpen S)
    {ε : ℝ} {b c f g : Field} (hf : ParabolicC21On f S) (hg : ParabolicC21On g S) :
    ∀ p ∈ S, linearOp ε b c (fun x t => f x t - g x t) p.1 p.2 =
      linearOp ε b c f p.1 p.2 - linearOp ε b c g p.1 p.2 := by
  intro p hp
  let w : Field := fun x t => f x t - g x t
  have hdx_at : ∀ q ∈ S, HasDerivAt (fun x => w x q.2) (dx f q.1 q.2 - dx g q.1 q.2) q.1 :=
    fun q hq => (hf.has_dx q hq).sub (hg.has_dx q hq)
  have hdx_p : dx w p.1 p.2 = dx f p.1 p.2 - dx g p.1 p.2 := (hdx_at p hp).deriv
  have hdxx_p : dxx w p.1 p.2 = dxx f p.1 p.2 - dxx g p.1 p.2 := by
    obtain ⟨ρ, hρ_pos, hball⟩ := Metric.isOpen_iff.mp hS_open p hp
    refine (((hf.has_dxx p hp).sub (hg.has_dxx p hp)).congr_of_eventuallyEq ?_).deriv
    filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ : p.1 ∈ Ioo (p.1 - ρ) (p.1 + ρ))] with x hx
    have hq : (x, p.2) ∈ Metric.ball p ρ := by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
      exact max_lt (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]) hρ_pos
    exact (hdx_at (x, p.2) (hball hq)).deriv
  have hdt_p : dt w p.1 p.2 = dt f p.1 p.2 - dt g p.1 p.2 :=
    ((hf.has_dt p hp).sub (hg.has_dt p hp)).deriv
  dsimp [linearOp]
  rw [hdxx_p, hdt_p, hdx_p]
  change _ = _
  ring

private lemma linearOp_eq_rhs {ε lam : ℝ} (hε : 0 < ε) {b_mul A_eval f_eval u v : Field} {x t : ℝ}
    (hb : b_mul x t = A_eval x t)
    (heq : dt u x t - dxx u x t + (A_eval x t / ε) * dx u x t + lam * u x t = lam * v x t - f_eval x t / ε) :
    linearOp ε b_mul (fun _ _ => ε * lam) u x t = f_eval x t - ε * lam * v x t := by
  dsimp [linearOp]
  rw [hb]
  have h1 : dxx u x t - dt u x t =
      (A_eval x t / ε) * dx u x t + lam * u x t - (lam * v x t - f_eval x t / ε) := by linarith
  rw [h1]
  field_simp [hε.ne']
  ring

private lemma d3_drift_bound {P : EquationData} {E ε : ℝ} {α β : Field}
    (hs : SideSmoothInputs P E ε) (c : D3Constants P E ε α β)
    {v : Field} (hv : D3Admissible P v) :
    PeriodicDriftBound P (fun x t => ε * d3Bm P ε v x t) (fun x t => ε * d3Bp P ε v x t) := by
  refine ⟨ε * c.bounds.M, mul_nonneg hs.eps_pos.le c.bounds.M_nn, fun p hp => ?_, fun p hp => ?_⟩
  · have h1 := c.bounds.Am_bd (v p.1 p.2) p ⟨hp.1.le, hp.2.le⟩
      (hv.range p ⟨⟨hp.1.le, hp.2.le.trans (hs.geometry.interface_inside p.2).2.le⟩, mem_univ _⟩)
    rw [abs_mul, abs_of_pos hs.eps_pos]
    exact mul_le_mul_of_nonneg_left h1 hs.eps_pos.le
  · have h1 := c.bounds.Ap_bd (v p.1 p.2) p ⟨hp.1.le, hp.2.le⟩
      (hv.range p ⟨⟨(hs.geometry.interface_inside p.2).1.le.trans hp.1.le, hp.2.le⟩, mem_univ _⟩)
    rw [abs_mul, abs_of_pos hs.eps_pos]
    exact mul_le_mul_of_nonneg_left h1 hs.eps_pos.le

private lemma d3_pos_zero_order {P : EquationData} {E ε : ℝ} {α β : Field}
    (hs : SideSmoothInputs P E ε) (c : D3Constants P E ε α β) :
    PositiveZeroOrder P (fun _ _ => ε * c.lam) (fun _ _ => ε * c.lam) :=
  ⟨ε * c.lam, mul_pos hs.eps_pos c.lam_pos, fun _ _ => le_rfl, fun _ _ => le_rfl⟩

theorem d3_invariance {P : EquationData} {E ε : ℝ} {α β : Field}
    (hs : SideSmoothInputs P E ε) (hb : OrderedBarrierPair P ε α β)
    (c : D3Constants P E ε α β) {v : Field}
    (hv : D3Admissible P v) (hv_loc : D3LocalHolder P v) (hv_trap : Trapped α v β) :
    Trapped α (mildMap hs c hv) β := by
  let u := mildMap hs c hv
  have hu_lin := mildMap_linPeriodic hs c hv hv_loc
  obtain ⟨hu_cls, hu_jump⟩ := periodicClass_of_linPeriodic hs.geometry hu_lin
  obtain ⟨hα_cls, hβ_cls⟩ := periodicClass_of_barrier hb
  let bm : Field := fun x t => ε * d3Bm P ε v x t
  let bp : Field := fun x t => ε * d3Bp P ε v x t
  let cm : Field := fun _ _ => ε * c.lam
  let cp : Field := fun _ _ => ε * c.lam
  have h_drift := d3_drift_bound hs c hv
  have h_pos := d3_pos_zero_order hs c
  have h_side_dom : ∀ {A f : DiplomPhysical.Pullback.FirstJet.Coeff}
      {D_closed : Set (ℝ × ℝ)}
      (hA_lip : ∀ u₁ u₂ p, p ∈ D_closed → u₁ ∈ Icc P.stateLo P.stateHi → u₂ ∈ Icc P.stateLo P.stateHi →
        |A u₁ p.1 p.2 ε / ε - A u₂ p.1 p.2 ε / ε| ≤ c.bounds.Lb * |u₁ - u₂|)
      (hf_lip : ∀ u₁ u₂ p, p ∈ D_closed → u₁ ∈ Icc P.stateLo P.stateHi → u₂ ∈ Icc P.stateLo P.stateHi →
        |f u₁ p.1 p.2 ε / ε - f u₂ p.1 p.2 ε / ε| ≤ c.bounds.Lk * |u₁ - u₂|)
      {p : ℝ × ℝ} (hp_closed : p ∈ D_closed) (_hp_strip : p ∈ closedStrip)
      {a b dxw : ℝ} (ha : a ∈ Icc P.stateLo P.stateHi) (hb_in : b ∈ Icc P.stateLo P.stateHi)
      (hab : a ≤ b) (hdx_bd : |dxw| ≤ c.G_B),
      (A b p.1 p.2 ε - A a p.1 p.2 ε) * dxw + (f b p.1 p.2 ε - f a p.1 p.2 ε) -
        ε * c.lam * (b - a) ≤ 0 := by
    intro A f D_closed hA_lip hf_lip p hp_closed _ a b dxw ha hb_in hab hdx_bd
    have hA_d : |A b p.1 p.2 ε - A a p.1 p.2 ε| ≤ ε * c.bounds.Lb * (b - a) := by
      have h1 := hA_lip b a p hp_closed hb_in ha
      rw [← sub_div, abs_div, abs_of_pos hs.eps_pos, abs_of_nonneg (sub_nonneg.mpr hab)] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hs.eps_pos.le
      rw [mul_div_cancel₀ _ hs.eps_pos.ne'] at h2
      exact h2.trans_eq (by ring)
    have hf_d : |f b p.1 p.2 ε - f a p.1 p.2 ε| ≤ ε * c.bounds.Lk * (b - a) := by
      have h1 := hf_lip b a p hp_closed hb_in ha
      rw [← sub_div, abs_div, abs_of_pos hs.eps_pos, abs_of_nonneg (sub_nonneg.mpr hab)] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hs.eps_pos.le
      rw [mul_div_cancel₀ _ hs.eps_pos.ne'] at h2
      exact h2.trans_eq (by ring)
    have hprod : (A b p.1 p.2 ε - A a p.1 p.2 ε) * dxw ≤ (ε * c.bounds.Lb * c.G_B) * (b - a) := by
      calc (A b p.1 p.2 ε - A a p.1 p.2 ε) * dxw
          ≤ |(A b p.1 p.2 ε - A a p.1 p.2 ε) * dxw| := le_abs_self _
        _ = |A b p.1 p.2 ε - A a p.1 p.2 ε| * |dxw| := abs_mul _ _
        _ ≤ (ε * c.bounds.Lb * (b - a)) * c.G_B :=
            mul_le_mul hA_d hdx_bd (abs_nonneg _) (mul_nonneg (mul_nonneg hs.eps_pos.le c.bounds.Lb_nn) (sub_nonneg.mpr hab))
        _ = (ε * c.bounds.Lb * c.G_B) * (b - a) := by ring
    have h_f : f b p.1 p.2 ε - f a p.1 p.2 ε ≤ (ε * c.bounds.Lk) * (b - a) :=
      (le_abs_self _).trans (hf_d.trans_eq (by ring))
    have hdom : ε * (c.bounds.Lk + c.bounds.Lb * c.G_B) * (b - a) ≤ ε * c.lam * (b - a) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c.lam_barrier_dom hs.eps_pos.le) (sub_nonneg.mpr hab)
    linarith
  have h_lower : ∀ p ∈ closedStrip, α p.1 p.2 ≤ u p.1 p.2 := by
    let w : Field := fun x t => u x t - α x t
    obtain ⟨hw_cls, hw_jump⟩ := periodicClass_sub hs.geometry hu_cls hα_cls
    have hw_neg_jump : NegativeJumpOn P w univ := fun t _ _ => by
      rw [hw_jump t, hu_jump t, zero_sub]
      unfold interfaceJump
      linarith [hb.jump_lower t]
    have hw_bdy : ∀ t : ℝ, 0 ≤ w (-1) t ∧ 0 ≤ w 1 t := fun t => by
      dsimp [w, u]
      rw [hu_lin.boundary_m t, hu_lin.boundary_p t]
      exact ⟨sub_nonneg.mpr (hb.boundary_m t).1, sub_nonneg.mpr (hb.boundary_p t).1⟩
    have hw_m : ∀ p ∈ leftOpen P.x0, linearOp ε bm cm w p.1 p.2 ≤ 0 := by
      intro p hp
      have hp_strip : p ∈ closedStrip := ⟨⟨hp.1.le, hp.2.le.trans (hs.geometry.interface_inside p.2).2.le⟩, mem_univ _⟩
      have heq := linearOp_sub_on_open (leftOpen_isOpen hs.geometry) (ε := ε) (b := bm) (c := cm)
        hu_lin.parabolic_m hα_cls.parabolic_m p hp
      have hu_eq : linearOp ε bm cm u p.1 p.2 = P.fm (v p.1 p.2) p.1 p.2 ε - ε * c.lam * v p.1 p.2 :=
        linearOp_eq_rhs hs.eps_pos (A_eval := fun x t => P.Am (v x t) x t ε)
          (f_eval := fun x t => P.fm (v x t) x t ε)
          (by dsimp [bm, d3Bm]; field_simp [hs.eps_pos.ne']) (hu_lin.equation_m p hp)
      have hα_eq : linearOp ε bm cm α p.1 p.2 =
          physicalResidual P.Am P.fm ε α p.1 p.2 +
          (P.Am (α p.1 p.2) p.1 p.2 ε - P.Am (v p.1 p.2) p.1 p.2 ε) * dx α p.1 p.2 +
          P.fm (α p.1 p.2) p.1 p.2 ε - ε * c.lam * α p.1 p.2 := by
        dsimp [linearOp, bm, cm, d3Bm, physicalResidual]
        rw [mul_div_cancel₀ _ hs.eps_pos.ne']
        ring
      have hdom := h_side_dom c.bounds.Am_lip c.bounds.fm_lip (p := p) ⟨hp.1.le, hp.2.le⟩ hp_strip
        (hb.range_lower p hp_strip) (hv.range p hp_strip) (hv_trap p hp_strip).1
        (c.barrier_dx_bd p (Or.inl hp)).1
      change linearOp ε bm cm (fun x t => u x t - α x t) p.1 p.2 ≤ 0
      rw [heq, hu_eq, hα_eq]
      have hop := hb.operator_lower_m p hp
      linarith
    have hw_p : ∀ p ∈ rightOpen P.x0, linearOp ε bp cp w p.1 p.2 ≤ 0 := by
      intro p hp
      have hp_strip : p ∈ closedStrip := ⟨⟨(hs.geometry.interface_inside p.2).1.le.trans hp.1.le, hp.2.le⟩, mem_univ _⟩
      have heq := linearOp_sub_on_open (rightOpen_isOpen hs.geometry) (ε := ε) (b := bp) (c := cp)
        hu_lin.parabolic_p hα_cls.parabolic_p p hp
      have hu_eq : linearOp ε bp cp u p.1 p.2 = P.fp (v p.1 p.2) p.1 p.2 ε - ε * c.lam * v p.1 p.2 :=
        linearOp_eq_rhs hs.eps_pos (A_eval := fun x t => P.Ap (v x t) x t ε)
          (f_eval := fun x t => P.fp (v x t) x t ε)
          (by dsimp [bp, d3Bp]; field_simp [hs.eps_pos.ne']) (hu_lin.equation_p p hp)
      have hα_eq : linearOp ε bp cp α p.1 p.2 =
          physicalResidual P.Ap P.fp ε α p.1 p.2 +
          (P.Ap (α p.1 p.2) p.1 p.2 ε - P.Ap (v p.1 p.2) p.1 p.2 ε) * dx α p.1 p.2 +
          P.fp (α p.1 p.2) p.1 p.2 ε - ε * c.lam * α p.1 p.2 := by
        dsimp [linearOp, bp, cp, d3Bp, physicalResidual]
        rw [mul_div_cancel₀ _ hs.eps_pos.ne']
        ring
      have hdom := h_side_dom c.bounds.Ap_lip c.bounds.fp_lip (p := p) ⟨hp.1.le, hp.2.le⟩ hp_strip
        (hb.range_lower p hp_strip) (hv.range p hp_strip) (hv_trap p hp_strip).1
        (c.barrier_dx_bd p (Or.inr hp)).1
      change linearOp ε bp cp (fun x t => u x t - α x t) p.1 p.2 ≤ 0
      rw [heq, hu_eq, hα_eq]
      have hop := hb.operator_lower_p p hp
      linarith
    have hnonneg := d4_complete.periodic_damped P ε bm bp cm cp w hs.geometry hs.x0_c1 hs.eps_pos
      hw_cls h_drift h_pos hw_neg_jump hw_bdy hw_m hw_p
    intro p hp; exact sub_nonneg.mp (hnonneg p hp)
  have h_upper : ∀ p ∈ closedStrip, u p.1 p.2 ≤ β p.1 p.2 := by
    let w : Field := fun x t => β x t - u x t
    obtain ⟨hw_cls, hw_jump⟩ := periodicClass_sub hs.geometry hβ_cls hu_cls
    have hw_neg_jump : NegativeJumpOn P w univ := fun t _ _ => by
      rw [hw_jump t, hu_jump t, sub_zero]
      unfold interfaceJump
      exact hb.jump_upper t
    have hw_bdy : ∀ t : ℝ, 0 ≤ w (-1) t ∧ 0 ≤ w 1 t := fun t => by
      dsimp [w, u]
      rw [hu_lin.boundary_m t, hu_lin.boundary_p t]
      exact ⟨sub_nonneg.mpr (hb.boundary_m t).2, sub_nonneg.mpr (hb.boundary_p t).2⟩
    have hw_m : ∀ p ∈ leftOpen P.x0, linearOp ε bm cm w p.1 p.2 ≤ 0 := by
      intro p hp
      have hp_strip : p ∈ closedStrip := ⟨⟨hp.1.le, hp.2.le.trans (hs.geometry.interface_inside p.2).2.le⟩, mem_univ _⟩
      have heq := linearOp_sub_on_open (leftOpen_isOpen hs.geometry) (ε := ε) (b := bm) (c := cm)
        hβ_cls.parabolic_m hu_lin.parabolic_m p hp
      have hu_eq : linearOp ε bm cm u p.1 p.2 = P.fm (v p.1 p.2) p.1 p.2 ε - ε * c.lam * v p.1 p.2 :=
        linearOp_eq_rhs hs.eps_pos (A_eval := fun x t => P.Am (v x t) x t ε)
          (f_eval := fun x t => P.fm (v x t) x t ε)
          (by dsimp [bm, d3Bm]; field_simp [hs.eps_pos.ne']) (hu_lin.equation_m p hp)
      have hβ_eq : linearOp ε bm cm β p.1 p.2 =
          physicalResidual P.Am P.fm ε β p.1 p.2 +
          (P.Am (β p.1 p.2) p.1 p.2 ε - P.Am (v p.1 p.2) p.1 p.2 ε) * dx β p.1 p.2 +
          P.fm (β p.1 p.2) p.1 p.2 ε - ε * c.lam * β p.1 p.2 := by
        dsimp [linearOp, bm, cm, d3Bm, physicalResidual]
        rw [mul_div_cancel₀ _ hs.eps_pos.ne']
        ring
      have hdom := h_side_dom c.bounds.Am_lip c.bounds.fm_lip (p := p) ⟨hp.1.le, hp.2.le⟩ hp_strip
        (hv.range p hp_strip) (hb.range_upper p hp_strip) (hv_trap p hp_strip).2
        (c.barrier_dx_bd p (Or.inl hp)).2
      change linearOp ε bm cm (fun x t => β x t - u x t) p.1 p.2 ≤ 0
      rw [heq, hu_eq, hβ_eq]
      have hop := hb.operator_upper_m p hp
      linarith
    have hw_p : ∀ p ∈ rightOpen P.x0, linearOp ε bp cp w p.1 p.2 ≤ 0 := by
      intro p hp
      have hp_strip : p ∈ closedStrip := ⟨⟨(hs.geometry.interface_inside p.2).1.le.trans hp.1.le, hp.2.le⟩, mem_univ _⟩
      have heq := linearOp_sub_on_open (rightOpen_isOpen hs.geometry) (ε := ε) (b := bp) (c := cp)
        hβ_cls.parabolic_p hu_lin.parabolic_p p hp
      have hu_eq : linearOp ε bp cp u p.1 p.2 = P.fp (v p.1 p.2) p.1 p.2 ε - ε * c.lam * v p.1 p.2 :=
        linearOp_eq_rhs hs.eps_pos (A_eval := fun x t => P.Ap (v x t) x t ε)
          (f_eval := fun x t => P.fp (v x t) x t ε)
          (by dsimp [bp, d3Bp]; field_simp [hs.eps_pos.ne']) (hu_lin.equation_p p hp)
      have hβ_eq : linearOp ε bp cp β p.1 p.2 =
          physicalResidual P.Ap P.fp ε β p.1 p.2 +
          (P.Ap (β p.1 p.2) p.1 p.2 ε - P.Ap (v p.1 p.2) p.1 p.2 ε) * dx β p.1 p.2 +
          P.fp (β p.1 p.2) p.1 p.2 ε - ε * c.lam * β p.1 p.2 := by
        dsimp [linearOp, bp, cp, d3Bp, physicalResidual]
        rw [mul_div_cancel₀ _ hs.eps_pos.ne']
        ring
      have hdom := h_side_dom c.bounds.Ap_lip c.bounds.fp_lip (p := p) ⟨hp.1.le, hp.2.le⟩ hp_strip
        (hv.range p hp_strip) (hb.range_upper p hp_strip) (hv_trap p hp_strip).2
        (c.barrier_dx_bd p (Or.inr hp)).2
      change linearOp ε bp cp (fun x t => β x t - u x t) p.1 p.2 ≤ 0
      rw [heq, hu_eq, hβ_eq]
      have hop := hb.operator_upper_p p hp
      linarith
    have hnonneg := d4_complete.periodic_damped P ε bm bp cm cp w hs.geometry hs.x0_c1 hs.eps_pos
      hw_cls h_drift h_pos hw_neg_jump hw_bdy hw_m hw_p
    intro p hp; exact sub_nonneg.mp (hnonneg p hp)
  exact fun p hp => ⟨h_lower p hp, h_upper p hp⟩

theorem d3_order_preserving {P : EquationData} {E ε : ℝ} {α β : Field}
    (hs : SideSmoothInputs P E ε) (c : D3Constants P E ε α β) {v₁ v₂ : Field}
    (hv₁ : D3Admissible P v₁) (hv₁_loc : D3LocalHolder P v₁)
    (hv₂ : D3Admissible P v₂) (hv₂_loc : D3LocalHolder P v₂)
    (hle : ∀ p ∈ closedStrip, v₁ p.1 p.2 ≤ v₂ p.1 p.2) :
    ∀ p ∈ closedStrip, mildMap hs c hv₁ p.1 p.2 ≤ mildMap hs c hv₂ p.1 p.2 := by
  let u₁ := mildMap hs c hv₁
  let u₂ := mildMap hs c hv₂
  have hu₁_lin := mildMap_linPeriodic hs c hv₁ hv₁_loc
  have hu₂_lin := mildMap_linPeriodic hs c hv₂ hv₂_loc
  obtain ⟨hu₁_cls, hu₁_jump⟩ := periodicClass_of_linPeriodic hs.geometry hu₁_lin
  obtain ⟨hu₂_cls, hu₂_jump⟩ := periodicClass_of_linPeriodic hs.geometry hu₂_lin
  let bm : Field := fun x t => ε * d3Bm P ε v₂ x t
  let bp : Field := fun x t => ε * d3Bp P ε v₂ x t
  let cm : Field := fun _ _ => ε * c.lam
  let cp : Field := fun _ _ => ε * c.lam
  let w : Field := fun x t => u₂ x t - u₁ x t
  obtain ⟨hw_cls, hw_jump⟩ := periodicClass_sub hs.geometry hu₂_cls hu₁_cls
  have hw_neg_jump : NegativeJumpOn P w univ := fun t _ _ => by
    rw [hw_jump t, hu₂_jump t, hu₁_jump t, sub_self]
  have hw_bdy : ∀ t : ℝ, 0 ≤ w (-1) t ∧ 0 ≤ w 1 t := fun t => by
    dsimp [w, u₂, u₁]
    rw [hu₂_lin.boundary_m t, hu₁_lin.boundary_m t, hu₂_lin.boundary_p t, hu₁_lin.boundary_p t]
    exact ⟨(sub_self _).ge, (sub_self _).ge⟩
  have h_diff_dom : ∀ {A f : DiplomPhysical.Pullback.FirstJet.Coeff}
      {D_closed : Set (ℝ × ℝ)}
      (hA_lip : ∀ u₁ u₂ p, p ∈ D_closed → u₁ ∈ Icc P.stateLo P.stateHi → u₂ ∈ Icc P.stateLo P.stateHi →
        |A u₁ p.1 p.2 ε / ε - A u₂ p.1 p.2 ε / ε| ≤ c.bounds.Lb * |u₁ - u₂|)
      (hf_lip : ∀ u₁ u₂ p, p ∈ D_closed → u₁ ∈ Icc P.stateLo P.stateHi → u₂ ∈ Icc P.stateLo P.stateHi →
        |f u₁ p.1 p.2 ε / ε - f u₂ p.1 p.2 ε / ε| ≤ c.bounds.Lk * |u₁ - u₂|)
      {p : ℝ × ℝ} (hp_closed : p ∈ D_closed) (hp_strip : p ∈ closedStrip) (hp_open : p ∈ openStrip),
      (A (v₂ p.1 p.2) p.1 p.2 ε - A (v₁ p.1 p.2) p.1 p.2 ε) * dx u₁ p.1 p.2 +
        (f (v₂ p.1 p.2) p.1 p.2 ε - f (v₁ p.1 p.2) p.1 p.2 ε) -
        ε * c.lam * (v₂ p.1 p.2 - v₁ p.1 p.2) ≤ 0 := by
    intro A f D_closed hA_lip hf_lip p hp_closed hp_strip hp_open
    have h12 := hle p hp_strip
    have hA_d : |A (v₂ p.1 p.2) p.1 p.2 ε - A (v₁ p.1 p.2) p.1 p.2 ε| ≤
        ε * c.bounds.Lb * (v₂ p.1 p.2 - v₁ p.1 p.2) := by
      have h1 := hA_lip (v₂ p.1 p.2) (v₁ p.1 p.2) p hp_closed (hv₂.range p hp_strip) (hv₁.range p hp_strip)
      rw [← sub_div, abs_div, abs_of_pos hs.eps_pos, abs_of_nonneg (sub_nonneg.mpr h12)] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hs.eps_pos.le
      rw [mul_div_cancel₀ _ hs.eps_pos.ne'] at h2
      exact h2.trans_eq (by ring)
    have hf_d : |f (v₂ p.1 p.2) p.1 p.2 ε - f (v₁ p.1 p.2) p.1 p.2 ε| ≤
        ε * c.bounds.Lk * (v₂ p.1 p.2 - v₁ p.1 p.2) := by
      have h1 := hf_lip (v₂ p.1 p.2) (v₁ p.1 p.2) p hp_closed (hv₂.range p hp_strip) (hv₁.range p hp_strip)
      rw [← sub_div, abs_div, abs_of_pos hs.eps_pos, abs_of_nonneg (sub_nonneg.mpr h12)] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hs.eps_pos.le
      rw [mul_div_cancel₀ _ hs.eps_pos.ne'] at h2
      exact h2.trans_eq (by ring)
    have hdx_bd := mildMap_dx_le hs c hv₁ p hp_open
    have hprod : (A (v₂ p.1 p.2) p.1 p.2 ε - A (v₁ p.1 p.2) p.1 p.2 ε) * dx u₁ p.1 p.2 ≤
        (ε * c.bounds.Lb * c.K_lam) * (v₂ p.1 p.2 - v₁ p.1 p.2) := by
      calc (A (v₂ p.1 p.2) p.1 p.2 ε - A (v₁ p.1 p.2) p.1 p.2 ε) * dx u₁ p.1 p.2
          ≤ |(A (v₂ p.1 p.2) p.1 p.2 ε - A (v₁ p.1 p.2) p.1 p.2 ε) * dx u₁ p.1 p.2| := le_abs_self _
        _ = |A (v₂ p.1 p.2) p.1 p.2 ε - A (v₁ p.1 p.2) p.1 p.2 ε| * |dx u₁ p.1 p.2| := abs_mul _ _
        _ ≤ (ε * c.bounds.Lb * (v₂ p.1 p.2 - v₁ p.1 p.2)) * c.K_lam :=
            mul_le_mul hA_d hdx_bd (abs_nonneg _) (mul_nonneg (mul_nonneg hs.eps_pos.le c.bounds.Lb_nn) (sub_nonneg.mpr h12))
        _ = (ε * c.bounds.Lb * c.K_lam) * (v₂ p.1 p.2 - v₁ p.1 p.2) := by ring
    have hf_le : f (v₂ p.1 p.2) p.1 p.2 ε - f (v₁ p.1 p.2) p.1 p.2 ε ≤
        (ε * c.bounds.Lk) * (v₂ p.1 p.2 - v₁ p.1 p.2) :=
      (le_abs_self _).trans (hf_d.trans_eq (by ring))
    have hdom := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c.lam_grad_dom hs.eps_pos.le)
      (sub_nonneg.mpr h12)
    linarith
  have hw_m : ∀ p ∈ leftOpen P.x0, linearOp ε bm cm w p.1 p.2 ≤ 0 := by
    intro p hp
    have hp_open : p ∈ openStrip := leftOpen_subset_openStrip hs.geometry hp
    have hp_strip : p ∈ closedStrip := ⟨⟨hp_open.1.1.le, hp_open.1.2.le⟩, mem_univ _⟩
    have heq := linearOp_sub_on_open (leftOpen_isOpen hs.geometry) (ε := ε) (b := bm) (c := cm)
      hu₂_lin.parabolic_m hu₁_lin.parabolic_m p hp
    have hu₂_eq : linearOp ε bm cm u₂ p.1 p.2 = P.fm (v₂ p.1 p.2) p.1 p.2 ε - ε * c.lam * v₂ p.1 p.2 :=
      linearOp_eq_rhs hs.eps_pos (A_eval := fun x t => P.Am (v₂ x t) x t ε)
        (f_eval := fun x t => P.fm (v₂ x t) x t ε)
        (by dsimp [bm, d3Bm]; field_simp [hs.eps_pos.ne']) (hu₂_lin.equation_m p hp)
    have hu₁_eq : linearOp ε bm cm u₁ p.1 p.2 =
        P.fm (v₁ p.1 p.2) p.1 p.2 ε - ε * c.lam * v₁ p.1 p.2 -
        (P.Am (v₂ p.1 p.2) p.1 p.2 ε - P.Am (v₁ p.1 p.2) p.1 p.2 ε) * dx u₁ p.1 p.2 := by
      have h0 := linearOp_eq_rhs hs.eps_pos (u := u₁) (v := v₁)
        (b_mul := fun x t => ε * d3Bm P ε v₁ x t)
        (A_eval := fun x t => P.Am (v₁ x t) x t ε) (f_eval := fun x t => P.fm (v₁ x t) x t ε)
        (by dsimp [d3Bm]; field_simp [hs.eps_pos.ne']) (hu₁_lin.equation_m p hp)
      dsimp [linearOp, bm, cm, d3Bm] at h0 ⊢
      rw [mul_div_cancel₀ _ hs.eps_pos.ne'] at h0 ⊢
      linarith
    have hdom := h_diff_dom c.bounds.Am_lip c.bounds.fm_lip ⟨hp.1.le, hp.2.le⟩ hp_strip hp_open
    change linearOp ε bm cm (fun x t => u₂ x t - u₁ x t) p.1 p.2 ≤ 0
    rw [heq, hu₂_eq, hu₁_eq]
    linarith
  have hw_p : ∀ p ∈ rightOpen P.x0, linearOp ε bp cp w p.1 p.2 ≤ 0 := by
    intro p hp
    have hp_open : p ∈ openStrip := rightOpen_subset_openStrip hs.geometry hp
    have hp_strip : p ∈ closedStrip := ⟨⟨hp_open.1.1.le, hp_open.1.2.le⟩, mem_univ _⟩
    have heq := linearOp_sub_on_open (rightOpen_isOpen hs.geometry) (ε := ε) (b := bp) (c := cp)
      hu₂_lin.parabolic_p hu₁_lin.parabolic_p p hp
    have hu₂_eq : linearOp ε bp cp u₂ p.1 p.2 = P.fp (v₂ p.1 p.2) p.1 p.2 ε - ε * c.lam * v₂ p.1 p.2 :=
      linearOp_eq_rhs hs.eps_pos (A_eval := fun x t => P.Ap (v₂ x t) x t ε)
        (f_eval := fun x t => P.fp (v₂ x t) x t ε)
        (by dsimp [bp, d3Bp]; field_simp [hs.eps_pos.ne']) (hu₂_lin.equation_p p hp)
    have hu₁_eq : linearOp ε bp cp u₁ p.1 p.2 =
        P.fp (v₁ p.1 p.2) p.1 p.2 ε - ε * c.lam * v₁ p.1 p.2 -
        (P.Ap (v₂ p.1 p.2) p.1 p.2 ε - P.Ap (v₁ p.1 p.2) p.1 p.2 ε) * dx u₁ p.1 p.2 := by
      have h0 := linearOp_eq_rhs hs.eps_pos (u := u₁) (v := v₁)
        (b_mul := fun x t => ε * d3Bp P ε v₁ x t)
        (A_eval := fun x t => P.Ap (v₁ x t) x t ε) (f_eval := fun x t => P.fp (v₁ x t) x t ε)
        (by dsimp [d3Bp]; field_simp [hs.eps_pos.ne']) (hu₁_lin.equation_p p hp)
      dsimp [linearOp, bp, cp, d3Bp] at h0 ⊢
      rw [mul_div_cancel₀ _ hs.eps_pos.ne'] at h0 ⊢
      linarith
    have hdom := h_diff_dom c.bounds.Ap_lip c.bounds.fp_lip ⟨hp.1.le, hp.2.le⟩ hp_strip hp_open
    change linearOp ε bp cp (fun x t => u₂ x t - u₁ x t) p.1 p.2 ≤ 0
    rw [heq, hu₂_eq, hu₁_eq]
    linarith
  have hnonneg := d4_complete.periodic_damped P ε bm bp cm cp w hs.geometry hs.x0_c1 hs.eps_pos
    hw_cls (d3_drift_bound hs c hv₂) (d3_pos_zero_order hs c) hw_neg_jump hw_bdy hw_m hw_p
  intro p hp; exact sub_nonneg.mp (hnonneg p hp)

private structure D3Iter (P : EquationData) (α β : Field) where
  u : Field
  adm : D3Admissible P u
  loc : D3LocalHolder P u
  trap : Trapped α u β

private noncomputable def d3SeqIter {P : EquationData} {E ε : ℝ} {α β : Field}
    (hs : SideSmoothInputs P E ε) (hb : OrderedBarrierPair P ε α β)
    (c : D3Constants P E ε α β) : ℕ → D3Iter P α β
  | 0 =>
    { u := α
      adm := ⟨hb.continuous_lower, hb.periodic_lower, hb.range_lower⟩
      loc := (d3_barriers_local hb).1
      trap := fun p hp => ⟨le_rfl, hb.ordered p hp⟩ }
  | n + 1 =>
    let prev := d3SeqIter hs hb c n
    let fp := mildMapFP hs c prev.adm
    { u := mildMap hs c prev.adm
      adm := ⟨fp.u_continuous, fp.u_periodic, fun p hp => by
        have ht := d3_invariance hs hb c prev.adm prev.loc prev.trap p hp
        exact ⟨(hb.range_lower p hp).1.trans ht.1, ht.2.trans (hb.range_upper p hp).2⟩⟩
      loc := d3_localHolder_of_global
        ⟨mildMapHolderConst c, by
          dsimp [mildMapHolderConst]
          have := c.Mdx_nn; have := c.Mdt_nn; have := c.Md_nn
          have := c.Umax_nn; have := c.bounds.N_nn; have := c.bounds.M_nn; have := c.K_lam_nn
          positivity [c.lam_pos.le],
          mildMap_uniform_parabolicHolder hs c prev.adm⟩ hs.geometry
      trap := d3_invariance hs hb c prev.adm prev.loc prev.trap }

noncomputable def d3Seq {P : EquationData} {E ε : ℝ} {α β : Field}
    (hs : SideSmoothInputs P E ε) (hb : OrderedBarrierPair P ε α β)
    (c : D3Constants P E ε α β) (n : ℕ) : Field :=
  (d3SeqIter hs hb c n).u

lemma d3Seq_admissible {P : EquationData} {E ε : ℝ} {α β : Field}
    (hs : SideSmoothInputs P E ε) (hb : OrderedBarrierPair P ε α β)
    (c : D3Constants P E ε α β) (n : ℕ) :
    D3Admissible P (d3Seq hs hb c n) :=
  (d3SeqIter hs hb c n).adm

lemma d3Seq_localHolder {P : EquationData} {E ε : ℝ} {α β : Field}
    (hs : SideSmoothInputs P E ε) (hb : OrderedBarrierPair P ε α β)
    (c : D3Constants P E ε α β) (n : ℕ) :
    D3LocalHolder P (d3Seq hs hb c n) :=
  (d3SeqIter hs hb c n).loc

lemma d3Seq_trapped {P : EquationData} {E ε : ℝ} {α β : Field}
    (hs : SideSmoothInputs P E ε) (hb : OrderedBarrierPair P ε α β)
    (c : D3Constants P E ε α β) (n : ℕ) :
    Trapped α (d3Seq hs hb c n) β :=
  (d3SeqIter hs hb c n).trap

lemma d3Seq_step {P : EquationData} {E ε : ℝ} {α β : Field}
    (hs : SideSmoothInputs P E ε) (hb : OrderedBarrierPair P ε α β)
    (c : D3Constants P E ε α β) (n : ℕ) :
    d3Seq hs hb c (n + 1) = mildMap hs c (d3Seq_admissible hs hb c n) :=
  rfl

lemma d3Seq_monotone {P : EquationData} {E ε : ℝ} {α β : Field}
    (hs : SideSmoothInputs P E ε) (hb : OrderedBarrierPair P ε α β)
    (c : D3Constants P E ε α β) (n : ℕ) :
    ∀ p ∈ closedStrip, d3Seq hs hb c n p.1 p.2 ≤ d3Seq hs hb c (n + 1) p.1 p.2 := by
  induction n with
  | zero => exact fun p hp => (d3Seq_trapped hs hb c 1 p hp).1
  | succ k ih =>
    intro p hp
    change mildMap hs c (d3Seq_admissible hs hb c k) p.1 p.2 ≤
      mildMap hs c (d3Seq_admissible hs hb c (k + 1)) p.1 p.2
    exact d3_order_preserving hs c (d3Seq_admissible hs hb c k) (d3Seq_localHolder hs hb c k)
      (d3Seq_admissible hs hb c (k + 1)) (d3Seq_localHolder hs hb c (k + 1)) ih p hp

lemma d3Seq_uniform_parabolicHolder {P : EquationData} {E ε : ℝ} {α β : Field}
    (hs : SideSmoothInputs P E ε) (hb : OrderedBarrierPair P ε α β)
    (c : D3Constants P E ε α β) (n : ℕ) :
    ∀ p ∈ closedStrip, ∀ q ∈ closedStrip,
      |d3Seq hs hb c (n + 1) p.1 p.2 - d3Seq hs hb c (n + 1) q.1 q.2| ≤
        mildMapHolderConst c * (parabolicDist p q) ^ (1 / 2 : ℝ) :=
  fun p hp q hq => by
    rw [d3Seq_step hs hb c n]
    exact mildMap_uniform_parabolicHolder hs c (d3Seq_admissible hs hb c n) p hp q hq

end Rev129PeriodicTransmission
