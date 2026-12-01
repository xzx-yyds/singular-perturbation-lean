import SingularPerturbation.Rev129D2SpatialC1

namespace Rev129PeriodicTransmission

open MeasureTheory Set Filter DiplomPhysical
open scoped Topology Interval

lemma periodic_zmul {f : ℝ → ℝ} {T : ℝ} (hper : ∀ t, f (t + T) = f t) (k : ℤ) (t : ℝ) :
    f (t + (k : ℝ) * T) = f t := by
  induction k using Int.induction_on generalizing t with
  | zero => simp
  | succ n ih =>
    have heq : t + ((↑(n : ℤ) + 1 : ℤ) : ℝ) * T = (t + ((n : ℤ) : ℝ) * T) + T := by
      push_cast; ring
    rw [heq, hper, ih]
  | pred n ih =>
    have h1 : f ((t - T) + T) = f (t - T) := hper (t - T)
    have hstep : f (t - T) = f t := by simpa [sub_add_cancel] using h1.symm
    have heq : t + ((-↑n - 1 : ℤ) : ℝ) * T = (t - T) + ((-↑n : ℤ) : ℝ) * T := by
      push_cast; ring
    rw [heq, ih (t - T), hstep]

lemma periodic_deriv {f : ℝ → ℝ} {T : ℝ} (hf : ContDiff ℝ 1 f)
    (hper : ∀ t, f (t + T) = f t) (t : ℝ) :
    deriv f (t + T) = deriv f t := by
  have hd : HasDerivAt f (deriv f (t + T)) (t + T) :=
    (hf.differentiable (by decide) (t + T)).hasDerivAt
  have hcomp : HasDerivAt f (deriv f (t + T)) t := by
    have hs := (hd.comp t ((hasDerivAt_id t).add_const T)).congr_deriv (mul_one _)
    convert hs using 1
    ext s
    exact (hper s).symm
  exact hcomp.deriv.symm

lemma continuous_periodic_bounded {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hf : Continuous f) (hper : ∀ t, f (t + T) = f t) :
    ∃ M ≥ 0, ∀ t, |f t| ≤ M := by
  have hne : (Icc (0 : ℝ) T).Nonempty := ⟨0, left_mem_Icc.mpr hT.le⟩
  obtain ⟨t0, _, ht0⟩ := isCompact_Icc.exists_isMaxOn hne hf.abs.continuousOn
  refine ⟨|f t0|, abs_nonneg _, fun t => ?_⟩
  let k : ℤ := ⌊t / T⌋
  let r : ℝ := t - (k : ℝ) * T
  have hk_le : (k : ℝ) ≤ t / T := Int.floor_le (t / T)
  have hlt_k1 : t / T < (k : ℝ) + 1 := Int.lt_floor_add_one (t / T)
  have hr_nonneg : 0 ≤ r := by
    dsimp [r]
    have := mul_le_mul_of_nonneg_right hk_le hT.le
    rw [div_mul_cancel₀ _ hT.ne'] at this
    linarith
  have hr_le : r ≤ T := by
    dsimp [r]
    have := mul_lt_mul_of_pos_right hlt_k1 hT
    rw [div_mul_cancel₀ _ hT.ne'] at this
    linarith
  have hfeq : f t = f r := by
    have ht : t = r + (k : ℝ) * T := by dsimp [r]; ring
    conv_lhs => rw [ht]
    exact periodic_zmul hper k r
  rw [hfeq]
  exact ht0 ⟨hr_nonneg, hr_le⟩

lemma combinedSide_eq_left {x0 : ℝ → ℝ} {fm fp : Field} {p : ℝ × ℝ}
    (hp : p ∈ leftOpen x0) :
    combinedSide x0 fm fp p.1 p.2 = fm p.1 p.2 := by
  simp [combinedSide, hp]

lemma combinedSide_eq_right {x0 : ℝ → ℝ} {fm fp : Field} {p : ℝ × ℝ}
    (hp : p ∈ rightOpen x0) :
    combinedSide x0 fm fp p.1 p.2 = fp p.1 p.2 := by
  have hnot : p ∉ leftOpen x0 := fun hm => by linarith [hm.2, hp.1]
  simp [combinedSide, hnot, hp]

lemma combinedSide_periodic_gen (P : EquationData) (hgeom : PhysicalGeometry P)
    (fm fp : Field) (hm_per : ∀ p ∈ leftOpen P.x0, fm p.1 (p.2 + P.T) = fm p.1 p.2)
    (hp_per : ∀ p ∈ rightOpen P.x0, fp p.1 (p.2 + P.T) = fp p.1 p.2) :
    ∀ x t, combinedSide P.x0 fm fp x (t + P.T) = combinedSide P.x0 fm fp x t := by
  intro x t
  have hx0 : P.x0 (t + P.T) = P.x0 t := hgeom.interface_periodic t
  dsimp [combinedSide]
  have hL : ((x, t + P.T) ∈ leftOpen P.x0) ↔ ((x, t) ∈ leftOpen P.x0) := by
    simp [leftOpen, hx0]
  have hR : ((x, t + P.T) ∈ rightOpen P.x0) ↔ ((x, t) ∈ rightOpen P.x0) := by
    simp [rightOpen, hx0]
  by_cases hm : (x, t) ∈ leftOpen P.x0
  · have hm' : (x, t + P.T) ∈ leftOpen P.x0 := hL.mpr hm
    simp only [hm', hm, ↓reduceIte]
    exact hm_per (x, t) hm
  · have hm' : (x, t + P.T) ∉ leftOpen P.x0 := fun h => hm (hL.mp h)
    simp only [hm', hm, ↓reduceIte]
    by_cases hp : (x, t) ∈ rightOpen P.x0
    · have hp' : (x, t + P.T) ∈ rightOpen P.x0 := hR.mpr hp
      simp only [hp', hp, ↓reduceIte]
      exact hp_per (x, t) hp
    · have hp' : (x, t + P.T) ∉ rightOpen P.x0 := fun h => hp (hR.mp h)
      simp only [hp', hp, ↓reduceIte]

lemma combinedSide_b_measBounded {P : EquationData} {bm bp hm hp : Field} {Bdr : ℝ}
    (hdata : LinMeasData P bm bp hm hp Bdr) :
    MeasBounded (combinedSide P.x0 bm bp) Bdr where
  nonneg := hdata.Bdr_nonneg
  meas := hdata.b_meas
  bound := fun p _ => by
    dsimp [combinedSide]
    split_ifs with hL hR
    · exact hdata.bm_bound p hL
    · exact hdata.bp_bound p hR
    · simpa using hdata.Bdr_nonneg

lemma combinedSide_h_measBounded {P : EquationData} {bm bp hm hp : Field} {Bdr : ℝ}
    (hdata : LinMeasData P bm bp hm hp Bdr) :
    ∃ Mh, MeasBounded (combinedSide P.x0 hm hp) Mh := by
  obtain ⟨Mh, hMh_nn, hLm, hLp⟩ := hdata.h_bound
  refine ⟨Mh, hMh_nn, hdata.h_meas, fun p _ => ?_⟩
  dsimp [combinedSide]
  split_ifs with hL hR
  · exact hLm p hL
  · exact hLp p hR
  · simpa using hMh_nn

lemma stripSupNorm_nonneg {f : Field} {S : Set (ℝ × ℝ)} (hS : S.Nonempty) :
    0 ≤ stripSupNorm f S := by
  rcases hS with ⟨p, hp⟩
  by_cases hbdd : BddAbove ((fun q : ℝ × ℝ => |f q.1 q.2|) '' S)
  · exact (abs_nonneg (f p.1 p.2)).trans (le_csSup hbdd ⟨p, hp, rfl⟩)
  · simp [stripSupNorm, Real.sSup_of_not_bddAbove hbdd]

lemma abs_le_stripSupNorm {f : Field} {S : Set (ℝ × ℝ)} {M : ℝ}
    (hM : ∀ p ∈ S, |f p.1 p.2| ≤ M) {p : ℝ × ℝ} (hp : p ∈ S) :
    |f p.1 p.2| ≤ stripSupNorm f S :=
  le_csSup ⟨M, fun _ ⟨q, hq, hy⟩ => hy ▸ hM q hq⟩ ⟨p, hp, rfl⟩

lemma stripSupNorm_le {f : Field} {S : Set (ℝ × ℝ)} (hS : S.Nonempty) {M : ℝ} (_hM0 : 0 ≤ M)
    (hM : ∀ p ∈ S, |f p.1 p.2| ≤ M) :
    stripSupNorm f S ≤ M := by
  refine csSup_le (hS.image _) ?_
  rintro _ ⟨p, hp, rfl⟩
  exact hM p hp

lemma affineLift_continuous {P : EquationData} {bm bp hm hp : Field} {Bdr : ℝ}
    (hdata : LinMeasData P bm bp hm hp Bdr) :
    Continuous (Function.uncurry (affineLift P)) := by
  have hum : Continuous P.um := (hdata.um_c2.continuous)
  have hup : Continuous P.up := (hdata.up_c2.continuous)
  unfold Function.uncurry affineLift
  fun_prop

lemma affineLiftDx_continuous {P : EquationData} {bm bp hm hp : Field} {Bdr : ℝ}
    (hdata : LinMeasData P bm bp hm hp Bdr) :
    Continuous (Function.uncurry (affineLiftDx P)) := by
  have hum : Continuous P.um := hdata.um_c2.continuous
  have hup : Continuous P.up := hdata.up_c2.continuous
  unfold Function.uncurry affineLiftDx
  fun_prop

lemma affineLiftDt_continuous {P : EquationData} {bm bp hm hp : Field} {Bdr : ℝ}
    (hdata : LinMeasData P bm bp hm hp Bdr) :
    Continuous (Function.uncurry (affineLiftDt P)) := by
  have hum' : Continuous (deriv P.um) := (hdata.um_c2.continuous_deriv (by decide))
  have hup' : Continuous (deriv P.up) := (hdata.up_c2.continuous_deriv (by decide))
  unfold Function.uncurry affineLiftDt
  fun_prop

lemma affineLift_periodic {P : EquationData} {bm bp hm hp : Field} {Bdr : ℝ}
    (hdata : LinMeasData P bm bp hm hp Bdr) (x t : ℝ) :
    affineLift P x (t + P.T) = affineLift P x t := by
  simp [affineLift, hdata.um_periodic t, hdata.up_periodic t]

lemma affineLiftDx_periodic {P : EquationData} {bm bp hm hp : Field} {Bdr : ℝ}
    (hdata : LinMeasData P bm bp hm hp Bdr) (x t : ℝ) :
    affineLiftDx P x (t + P.T) = affineLiftDx P x t := by
  simp [affineLiftDx, hdata.um_periodic t, hdata.up_periodic t]

lemma affineLiftDt_periodic {P : EquationData} {bm bp hm hp : Field} {Bdr : ℝ}
    (hdata : LinMeasData P bm bp hm hp Bdr) (x t : ℝ) :
    affineLiftDt P x (t + P.T) = affineLiftDt P x t := by
  have hm1 : ContDiff ℝ 1 P.um := hdata.um_c2.of_le (by decide)
  have hp1 : ContDiff ℝ 1 P.up := hdata.up_c2.of_le (by decide)
  simp [affineLiftDt, periodic_deriv hm1 hdata.um_periodic t,
    periodic_deriv hp1 hdata.up_periodic t]

lemma affineLift_boundary_m (P : EquationData) (t : ℝ) : affineLift P (-1) t = P.um t := by
  simp [affineLift]; ring

lemma affineLift_boundary_p (P : EquationData) (t : ℝ) : affineLift P 1 t = P.up t := by
  simp [affineLift]; ring

lemma affineLift_hasDerivAt_x (P : EquationData) (x t : ℝ) :
    HasDerivAt (fun y => affineLift P y t) (affineLiftDx P x t) x := by
  have heq : (fun y => affineLift P y t) =
      fun y => (P.um t + P.up t) / 2 + ((P.up t - P.um t) / 2) * y := by
    funext y; dsimp [affineLift]; ring
  rw [heq]
  have hd : HasDerivAt (fun y => (P.um t + P.up t) / 2 + ((P.up t - P.um t) / 2) * y)
      ((P.up t - P.um t) / 2) x := by
    simpa using (((hasDerivAt_id x).const_mul ((P.up t - P.um t) / 2)).const_add
      ((P.um t + P.up t) / 2))
  simpa [affineLiftDx] using hd

lemma affineLift_dx (P : EquationData) (x t : ℝ) :
    dx (affineLift P) x t = affineLiftDx P x t :=
  (affineLift_hasDerivAt_x P x t).deriv

lemma affineLift_hasDerivAt_xx (P : EquationData) (x t : ℝ) :
    HasDerivAt (fun y => dx (affineLift P) y t) 0 x := by
  have heq : (fun y => dx (affineLift P) y t) = fun _ => (P.up t - P.um t) / 2 := by
    funext y; rw [affineLift_dx]; rfl
  rw [heq]
  exact hasDerivAt_const x _

lemma affineLift_dxx (P : EquationData) (x t : ℝ) : dxx (affineLift P) x t = 0 :=
  (affineLift_hasDerivAt_xx P x t).deriv

lemma affineLift_hasDerivAt_t {P : EquationData} {bm bp hm hp : Field} {Bdr : ℝ}
    (hdata : LinMeasData P bm bp hm hp Bdr) (x t : ℝ) :
    HasDerivAt (fun s => affineLift P x s) (affineLiftDt P x t) t := by
  have hum : HasDerivAt P.um (deriv P.um t) t :=
    (hdata.um_c2.differentiable (by decide) t).hasDerivAt
  have hup : HasDerivAt P.up (deriv P.up t) t :=
    (hdata.up_c2.differentiable (by decide) t).hasDerivAt
  have h1 := ((hum.const_mul (1 - x)).add (hup.const_mul (1 + x))).div_const 2
  simpa [affineLift, affineLiftDt] using h1

lemma affineLift_dt {P : EquationData} {bm bp hm hp : Field} {Bdr : ℝ}
    (hdata : LinMeasData P bm bp hm hp Bdr) (x t : ℝ) :
    dt (affineLift P) x t = affineLiftDt P x t :=
  (affineLift_hasDerivAt_t hdata x t).deriv

lemma affineLift_bounded_strip {P : EquationData} {bm bp hm hp : Field} {Bdr : ℝ}
    (hdata : LinMeasData P bm bp hm hp Bdr) :
    (∃ Md ≥ 0, ∀ p ∈ closedStrip, |affineLift P p.1 p.2| ≤ Md) ∧
    (∃ Mdx ≥ 0, ∀ p ∈ closedStrip, |affineLiftDx P p.1 p.2| ≤ Mdx) ∧
    (∃ Mdt ≥ 0, ∀ p ∈ closedStrip, |affineLiftDt P p.1 p.2| ≤ Mdt) := by
  have hT := hdata.geometry.period_pos
  obtain ⟨Mum, hMum0, hMum⟩ := continuous_periodic_bounded hT hdata.um_c2.continuous hdata.um_periodic
  obtain ⟨Mup, hMup0, hMup⟩ := continuous_periodic_bounded hT hdata.up_c2.continuous hdata.up_periodic
  have hm1 : ContDiff ℝ 1 P.um := hdata.um_c2.of_le (by decide)
  have hp1 : ContDiff ℝ 1 P.up := hdata.up_c2.of_le (by decide)
  obtain ⟨Mum', hMum'0, hMum'⟩ := continuous_periodic_bounded hT
    (hdata.um_c2.continuous_deriv (by decide)) (periodic_deriv hm1 hdata.um_periodic)
  obtain ⟨Mup', hMup'0, hMup'⟩ := continuous_periodic_bounded hT
    (hdata.up_c2.continuous_deriv (by decide)) (periodic_deriv hp1 hdata.up_periodic)
  refine ⟨⟨Mum + Mup, add_nonneg hMum0 hMup0, fun p hp => ?_⟩,
    ⟨(Mup + Mum) / 2, by positivity, fun p _ => ?_⟩,
    ⟨Mum' + Mup', add_nonneg hMum'0 hMup'0, fun p hp => ?_⟩⟩
  · have hx1 : |1 - p.1| ≤ 2 := by
      have : p.1 ∈ Icc (-1 : ℝ) 1 := hp.1
      rw [abs_le]; constructor <;> linarith [this.1, this.2]
    have hx2 : |1 + p.1| ≤ 2 := by
      have : p.1 ∈ Icc (-1 : ℝ) 1 := hp.1
      rw [abs_le]; constructor <;> linarith [this.1, this.2]
    dsimp [affineLift]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsum : |(1 - p.1) * P.um p.2 + (1 + p.1) * P.up p.2| ≤ 2 * Mum + 2 * Mup := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul hx1 (hMum p.2) (abs_nonneg _) (by positivity))
        (mul_le_mul hx2 (hMup p.2) (abs_nonneg _) (by positivity))
    linarith
  · dsimp [affineLiftDx]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsub : |P.up p.2 - P.um p.2| ≤ Mup + Mum :=
      (abs_sub _ _).trans (add_le_add (hMup p.2) (hMum p.2))
    linarith
  · have hx1 : |1 - p.1| ≤ 2 := by
      have : p.1 ∈ Icc (-1 : ℝ) 1 := hp.1
      rw [abs_le]; constructor <;> linarith [this.1, this.2]
    have hx2 : |1 + p.1| ≤ 2 := by
      have : p.1 ∈ Icc (-1 : ℝ) 1 := hp.1
      rw [abs_le]; constructor <;> linarith [this.1, this.2]
    dsimp [affineLiftDt]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsum : |(1 - p.1) * deriv P.um p.2 + (1 + p.1) * deriv P.up p.2| ≤ 2 * Mum' + 2 * Mup' := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul hx1 (hMum' p.2) (abs_nonneg _) (by positivity))
        (mul_le_mul hx2 (hMup' p.2) (abs_nonneg _) (by positivity))
    linarith

lemma affineLiftRHS_measBounded {P : EquationData} {bm bp hm hp : Field} {Bdr : ℝ}
    (hdata : LinMeasData P bm bp hm hp Bdr) (lam : ℝ) :
    MeasBounded (affineLiftRHS P bm bp hm hp lam)
      (stripSupNorm (affineLiftRHS P bm bp hm hp lam) closedStrip) := by
  obtain ⟨⟨Md, _, hMd⟩, ⟨Mdx, _, hMdx⟩, ⟨Mdt, _, hMdt⟩⟩ := affineLift_bounded_strip hdata
  obtain ⟨Mh, hh⟩ := combinedSide_h_measBounded hdata
  have hb := combinedSide_b_measBounded hdata
  have had_m : AEStronglyMeasurable (Function.uncurry (affineLift P)) (volume.restrict closedStrip) :=
    (affineLift_continuous hdata).continuousOn.aestronglyMeasurable
      (measurableSet_Icc.prod MeasurableSet.univ)
  have hadx_m : AEStronglyMeasurable (Function.uncurry (affineLiftDx P)) (volume.restrict closedStrip) :=
    (affineLiftDx_continuous hdata).continuousOn.aestronglyMeasurable
      (measurableSet_Icc.prod MeasurableSet.univ)
  have hadt_m : AEStronglyMeasurable (Function.uncurry (affineLiftDt P)) (volume.restrict closedStrip) :=
    (affineLiftDt_continuous hdata).continuousOn.aestronglyMeasurable
      (measurableSet_Icc.prod MeasurableSet.univ)
  have hmeas : AEStronglyMeasurable (Function.uncurry (affineLiftRHS P bm bp hm hp lam))
      (volume.restrict closedStrip) := by
    have heq : Function.uncurry (affineLiftRHS P bm bp hm hp lam) =
        fun p => combinedSide P.x0 hm hp p.1 p.2 - affineLiftDt P p.1 p.2 -
          combinedSide P.x0 bm bp p.1 p.2 * affineLiftDx P p.1 p.2 - lam * affineLift P p.1 p.2 :=
      rfl
    rw [heq]
    exact ((hh.meas.sub hadt_m).sub (hb.meas.mul hadx_m)).sub (had_m.const_mul lam)
  let M_raw : ℝ := Mh + Mdt + Bdr * Mdx + |lam| * Md
  have hMraw_bound : ∀ p ∈ closedStrip, |affineLiftRHS P bm bp hm hp lam p.1 p.2| ≤ M_raw := by
    intro p hp_strip
    dsimp [affineLiftRHS]
    have h1 := hh.bound p hp_strip
    have h2 := hMdt p hp_strip
    have h3 : |combinedSide P.x0 bm bp p.1 p.2 * affineLiftDx P p.1 p.2| ≤ Bdr * Mdx := by
      rw [abs_mul]
      exact mul_le_mul (hb.bound p hp_strip) (hMdx p hp_strip) (abs_nonneg _) hb.nonneg
    have h4 : |lam * affineLift P p.1 p.2| ≤ |lam| * Md := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hMd p hp_strip) (abs_nonneg lam)
    have htri : |combinedSide P.x0 hm hp p.1 p.2 - affineLiftDt P p.1 p.2 -
        combinedSide P.x0 bm bp p.1 p.2 * affineLiftDx P p.1 p.2 - lam * affineLift P p.1 p.2| ≤
        |combinedSide P.x0 hm hp p.1 p.2| + |affineLiftDt P p.1 p.2| +
        |combinedSide P.x0 bm bp p.1 p.2 * affineLiftDx P p.1 p.2| + |lam * affineLift P p.1 p.2| := by
      have t1 := abs_sub (combinedSide P.x0 hm hp p.1 p.2 - affineLiftDt P p.1 p.2 -
        combinedSide P.x0 bm bp p.1 p.2 * affineLiftDx P p.1 p.2) (lam * affineLift P p.1 p.2)
      have t2 := abs_sub (combinedSide P.x0 hm hp p.1 p.2 - affineLiftDt P p.1 p.2)
        (combinedSide P.x0 bm bp p.1 p.2 * affineLiftDx P p.1 p.2)
      have t3 := abs_sub (combinedSide P.x0 hm hp p.1 p.2) (affineLiftDt P p.1 p.2)
      linarith
    dsimp [M_raw]; linarith
  have hS_ne : (closedStrip : Set (ℝ × ℝ)).Nonempty :=
    ⟨(0, 0), ⟨by norm_num, mem_univ 0⟩⟩
  exact ⟨stripSupNorm_nonneg hS_ne, hmeas, fun _ hp => abs_le_stripSupNorm hMraw_bound hp⟩

lemma affineLiftRHS_periodic {P : EquationData} {bm bp hm hp : Field} {Bdr : ℝ}
    (hdata : LinMeasData P bm bp hm hp Bdr) (lam x t : ℝ) :
    affineLiftRHS P bm bp hm hp lam x (t + P.T) = affineLiftRHS P bm bp hm hp lam x t := by
  have hb_per := combinedSide_periodic_gen P hdata.geometry bm bp hdata.bm_periodic hdata.bp_periodic x t
  have hh_per := combinedSide_periodic_gen P hdata.geometry hm hp hdata.hm_periodic hdata.hp_periodic x t
  dsimp [affineLiftRHS]
  rw [hb_per, hh_per, affineLift_periodic hdata, affineLiftDx_periodic hdata,
    affineLiftDt_periodic hdata]

lemma ParabolicHolderOn.mono_exp {f : Field} {η η' : ℝ} {K : Set (ℝ × ℝ)}
    (hη' : 0 < η') (hη : η' ≤ η) (hK : ∃ D ≥ 0, ∀ p ∈ K, ∀ q ∈ K, parabolicDist p q ≤ D)
    (hf : ParabolicHolderOn f η K) :
    ParabolicHolderOn f η' K := by
  obtain ⟨L, hL, hLip⟩ := hf
  obtain ⟨D, hD, hdiam⟩ := hK
  let D1 : ℝ := max D 1
  have hD1 : 1 ≤ D1 := le_max_right D 1
  let L' : ℝ := L * D1 ^ (η - η')
  refine ⟨L', mul_nonneg hL (Real.rpow_nonneg (by positivity) _), fun p hp q hq => ?_⟩
  let d : ℝ := parabolicDist p q
  have hd_nn : 0 ≤ d := add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have h1 := hLip p hp q hq
  by_cases hd0 : d = 0
  · have hr : d ^ η = 0 := by rw [hd0]; exact Real.zero_rpow (by linarith)
    have hr' : d ^ η' = 0 := by rw [hd0]; exact Real.zero_rpow hη'.ne'
    simpa [d, hr, hr'] using h1
  · have hd_pos : 0 < d := lt_of_le_of_ne hd_nn (Ne.symm hd0)
    have hsplit : d ^ η = d ^ (η - η') * d ^ η' := by
      rw [← Real.rpow_add hd_pos]; ring_nf
    have hd_le_D1 : d ≤ D1 := (hdiam p hp q hq).trans (le_max_left D 1)
    have hpow_le : d ^ (η - η') ≤ D1 ^ (η - η') :=
      Real.rpow_le_rpow hd_nn hd_le_D1 (sub_nonneg.mpr hη)
    calc |f p.1 p.2 - f q.1 q.2| ≤ L * d ^ η := h1
      _ = (L * d ^ (η - η')) * d ^ η' := by rw [hsplit]; ring
      _ ≤ (L * D1 ^ (η - η')) * d ^ η' := by
          gcongr

lemma ParabolicHolderOn.add {f g : Field} {η : ℝ} {K : Set (ℝ × ℝ)}
    (hf : ParabolicHolderOn f η K) (hg : ParabolicHolderOn g η K) :
    ParabolicHolderOn (fun x t => f x t + g x t) η K := by
  obtain ⟨Lf, hLf, hf'⟩ := hf
  obtain ⟨Lg, hLg, hg'⟩ := hg
  refine ⟨Lf + Lg, add_nonneg hLf hLg, fun p hp q hq => ?_⟩
  have htri : |(f p.1 p.2 + g p.1 p.2) - (f q.1 q.2 + g q.1 q.2)| ≤
      |f p.1 p.2 - f q.1 q.2| + |g p.1 p.2 - g q.1 q.2| := by
    have : (f p.1 p.2 + g p.1 p.2) - (f q.1 q.2 + g q.1 q.2) =
        (f p.1 p.2 - f q.1 q.2) + (g p.1 p.2 - g q.1 q.2) := by ring
    rw [this]; exact abs_add_le _ _
  calc |(f p.1 p.2 + g p.1 p.2) - (f q.1 q.2 + g q.1 q.2)|
      ≤ Lf * parabolicDist p q ^ η + Lg * parabolicDist p q ^ η :=
        htri.trans (add_le_add (hf' p hp q hq) (hg' p hp q hq))
    _ = (Lf + Lg) * parabolicDist p q ^ η := by ring

lemma ParabolicHolderOn.sub {f g : Field} {η : ℝ} {K : Set (ℝ × ℝ)}
    (hf : ParabolicHolderOn f η K) (hg : ParabolicHolderOn g η K) :
    ParabolicHolderOn (fun x t => f x t - g x t) η K := by
  obtain ⟨Lf, hLf, hf'⟩ := hf
  obtain ⟨Lg, hLg, hg'⟩ := hg
  refine ⟨Lf + Lg, add_nonneg hLf hLg, fun p hp q hq => ?_⟩
  have htri : |(f p.1 p.2 - g p.1 p.2) - (f q.1 q.2 - g q.1 q.2)| ≤
      |f p.1 p.2 - f q.1 q.2| + |g p.1 p.2 - g q.1 q.2| := by
    have : (f p.1 p.2 - g p.1 p.2) - (f q.1 q.2 - g q.1 q.2) =
        (f p.1 p.2 - f q.1 q.2) - (g p.1 p.2 - g q.1 q.2) := by ring
    rw [this]; exact abs_sub _ _
  calc |(f p.1 p.2 - g p.1 p.2) - (f q.1 q.2 - g q.1 q.2)|
      ≤ Lf * parabolicDist p q ^ η + Lg * parabolicDist p q ^ η :=
        htri.trans (add_le_add (hf' p hp q hq) (hg' p hp q hq))
    _ = (Lf + Lg) * parabolicDist p q ^ η := by ring

lemma ParabolicHolderOn.const_mul {f : Field} {η : ℝ} {K : Set (ℝ × ℝ)}
    (hf : ParabolicHolderOn f η K) (c : ℝ) :
    ParabolicHolderOn (fun x t => c * f x t) η K := by
  obtain ⟨Lf, hLf, hf'⟩ := hf
  refine ⟨|c| * Lf, mul_nonneg (abs_nonneg c) hLf, fun p hp q hq => ?_⟩
  have : c * f p.1 p.2 - c * f q.1 q.2 = c * (f p.1 p.2 - f q.1 q.2) := by ring
  rw [this, abs_mul]
  exact (mul_le_mul_of_nonneg_left (hf' p hp q hq) (abs_nonneg c)).trans_eq (by ring)

lemma ParabolicHolderOn.mul {f g : Field} {η Mf Mg : ℝ} {K : Set (ℝ × ℝ)}
    (hf : ParabolicHolderOn f η K) (hg : ParabolicHolderOn g η K)
    (hMf : ∀ p ∈ K, |f p.1 p.2| ≤ Mf) (hMg : ∀ p ∈ K, |g p.1 p.2| ≤ Mg)
    (hMf0 : 0 ≤ Mf) (hMg0 : 0 ≤ Mg) :
    ParabolicHolderOn (fun x t => f x t * g x t) η K := by
  obtain ⟨Lf, hLf, hf'⟩ := hf
  obtain ⟨Lg, hLg, hg'⟩ := hg
  refine ⟨Mf * Lg + Mg * Lf, by positivity, fun p hp q hq => ?_⟩
  have hsplit : f p.1 p.2 * g p.1 p.2 - f q.1 q.2 * g q.1 q.2 =
      f p.1 p.2 * (g p.1 p.2 - g q.1 q.2) + (f p.1 p.2 - f q.1 q.2) * g q.1 q.2 := by ring
  rw [hsplit]
  have h1 := mul_le_mul (hMf p hp) (hg' p hp q hq) (abs_nonneg _) hMf0
  have h2 := mul_le_mul (hf' p hp q hq) (hMg q hq) (abs_nonneg _) (mul_nonneg hLf (by
    exact Real.rpow_nonneg (add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) _))
  calc |f p.1 p.2 * (g p.1 p.2 - g q.1 q.2) + (f p.1 p.2 - f q.1 q.2) * g q.1 q.2|
      ≤ |f p.1 p.2| * |g p.1 p.2 - g q.1 q.2| + |f p.1 p.2 - f q.1 q.2| * |g q.1 q.2| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ Mf * (Lg * parabolicDist p q ^ η) + (Lf * parabolicDist p q ^ η) * Mg := add_le_add h1 h2
    _ = (Mf * Lg + Mg * Lf) * parabolicDist p q ^ η := by ring

lemma ParabolicHolderOn.subset {f : Field} {η : ℝ} {K S : Set (ℝ × ℝ)}
    (hKS : K ⊆ S) (hf : ParabolicHolderOn f η S) :
    ParabolicHolderOn f η K := by
  obtain ⟨L, hL, hf'⟩ := hf
  exact ⟨L, hL, fun p hp q hq => hf' p (hKS hp) q (hKS hq)⟩

lemma ParabolicHolderOn.congr {f g : Field} {η : ℝ} {K : Set (ℝ × ℝ)}
    (heq : ∀ p ∈ K, f p.1 p.2 = g p.1 p.2) (hf : ParabolicHolderOn f η K) :
    ParabolicHolderOn g η K := by
  obtain ⟨L, hL, hf'⟩ := hf
  exact ⟨L, hL, fun p hp q hq => by simpa [heq p hp, heq q hq] using hf' p hp q hq⟩

lemma rect_parabolic_diam {a₁ a₂ t₁ t₂ : ℝ} (_ha : a₁ ≤ a₂) (_ht : t₁ ≤ t₂) :
    ∃ D ≥ 0, ∀ p ∈ Icc a₁ a₂ ×ˢ Icc t₁ t₂, ∀ q ∈ Icc a₁ a₂ ×ˢ Icc t₁ t₂, parabolicDist p q ≤ D := by
  refine ⟨(a₂ - a₁) + Real.sqrt (t₂ - t₁), by positivity, fun p hp q hq => ?_⟩
  have hx : |p.1 - q.1| ≤ a₂ - a₁ := by
    rw [abs_le]; constructor <;> linarith [hp.1.1, hp.1.2, hq.1.1, hq.1.2]
  have ht' : |p.2 - q.2| ≤ t₂ - t₁ := by
    rw [abs_le]; constructor <;> linarith [hp.2.1, hp.2.2, hq.2.1, hq.2.2]
  exact add_le_add hx (Real.sqrt_le_sqrt ht')

private lemma contDiff1_time_holderOn_rect {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    {a₁ a₂ t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    ParabolicHolderOn (fun _ t => φ t) 1 (Icc a₁ a₂ ×ˢ Icc t₁ t₂) := by
  have hcd : Continuous (deriv φ) := hφ.continuous_deriv (by decide)
  obtain ⟨s0, _, hs0⟩ := isCompact_Icc.exists_isMaxOn ⟨t₁, left_mem_Icc.mpr ht⟩ hcd.abs.continuousOn
  let M : ℝ := |deriv φ s0|
  let R : ℝ := Real.sqrt (t₂ - t₁)
  refine ⟨M * R, mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _), fun p hp q hq => ?_⟩
  have hmvt : |φ p.2 - φ q.2| ≤ M * |p.2 - q.2| := by
    have hbd : ∀ s ∈ Icc t₁ t₂, ‖deriv φ s‖ ≤ M := fun s hs => by
      simpa [Real.norm_eq_abs] using hs0 hs
    simpa [Real.norm_eq_abs, dist_eq_norm] using
      (convex_Icc t₁ t₂).norm_image_sub_le_of_norm_deriv_le
        (fun s _ => hφ.differentiable (by decide) s)
        hbd hq.2 hp.2
  have hts : |p.2 - q.2| ≤ R * Real.sqrt |p.2 - q.2| := by
    have hle : |p.2 - q.2| ≤ t₂ - t₁ := by
      rw [abs_le]; constructor <;> linarith [hp.2.1, hp.2.2, hq.2.1, hq.2.2]
    have hsq := Real.sqrt_le_sqrt hle
    calc |p.2 - q.2| = Real.sqrt |p.2 - q.2| * Real.sqrt |p.2 - q.2| :=
          (Real.mul_self_sqrt (abs_nonneg _)).symm
      _ ≤ R * Real.sqrt |p.2 - q.2| := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)
  have hdist : Real.sqrt |p.2 - q.2| ≤ parabolicDist p q := le_add_of_nonneg_left (abs_nonneg _)
  have hfinal : |φ p.2 - φ q.2| ≤ (M * R) * parabolicDist p q := by
    calc |φ p.2 - φ q.2| ≤ M * |p.2 - q.2| := hmvt
      _ ≤ M * (R * Real.sqrt |p.2 - q.2|) := mul_le_mul_of_nonneg_left hts (abs_nonneg _)
      _ = (M * R) * Real.sqrt |p.2 - q.2| := by ring
      _ ≤ (M * R) * parabolicDist p q := mul_le_mul_of_nonneg_left hdist (by positivity)
  simpa [Real.rpow_one] using hfinal

private lemma one_sub_x_holderOn_rect (K : Set (ℝ × ℝ)) :
    ParabolicHolderOn (fun x _ => 1 - x) 1 K := by
  refine ⟨1, zero_le_one, fun p _ q _ => ?_⟩
  have heq : (1 - p.1) - (1 - q.1) = -(p.1 - q.1) := by ring
  rw [heq, abs_neg, one_mul, Real.rpow_one]
  exact le_add_of_nonneg_right (Real.sqrt_nonneg _)

private lemma one_add_x_holderOn_rect (K : Set (ℝ × ℝ)) :
    ParabolicHolderOn (fun x _ => 1 + x) 1 K := by
  refine ⟨1, zero_le_one, fun p _ q _ => ?_⟩
  have heq : (1 + p.1) - (1 + q.1) = p.1 - q.1 := by ring
  rw [heq, one_mul, Real.rpow_one]
  exact le_add_of_nonneg_right (Real.sqrt_nonneg _)

lemma affineLift_holderOn_rect {P : EquationData} {bm bp hm hp : Field} {Bdr : ℝ}
    (hdata : LinMeasData P bm bp hm hp Bdr) {a₁ a₂ t₁ t₂ : ℝ} (_ha : a₁ ≤ a₂) (ht : t₁ ≤ t₂) :
    ParabolicHolderOn (affineLift P) 1 (Icc a₁ a₂ ×ˢ Icc t₁ t₂) := by
  let K := Icc a₁ a₂ ×ˢ Icc t₁ t₂
  have hum1 : ContDiff ℝ 1 P.um := hdata.um_c2.of_le (by decide)
  have hup1 : ContDiff ℝ 1 P.up := hdata.up_c2.of_le (by decide)
  have hT := hdata.geometry.period_pos
  obtain ⟨Mum, hMum0, hMum⟩ := continuous_periodic_bounded hT hdata.um_c2.continuous hdata.um_periodic
  obtain ⟨Mup, hMup0, hMup⟩ := continuous_periodic_bounded hT hdata.up_c2.continuous hdata.up_periodic
  have h1m_bd : ∀ p ∈ K, |1 - p.1| ≤ 1 + max |a₁| |a₂| := fun p hp => by
    have hp1 : |p.1| ≤ max |a₁| |a₂| := abs_le.mpr
      ⟨by linarith [hp.1.1, neg_le_abs a₁, neg_le_abs a₂, le_max_left |a₁| |a₂|],
       by linarith [hp.1.2, le_abs_self a₁, le_abs_self a₂, le_max_right |a₁| |a₂|]⟩
    calc |1 - p.1| ≤ |(1 : ℝ)| + |p.1| := abs_sub 1 p.1
      _ = 1 + |p.1| := by rw [abs_one]
      _ ≤ 1 + max |a₁| |a₂| := add_le_add_right hp1 1
  have h1p_bd : ∀ p ∈ K, |1 + p.1| ≤ 1 + max |a₁| |a₂| := fun p hp => by
    have hp1 : |p.1| ≤ max |a₁| |a₂| := abs_le.mpr
      ⟨by linarith [hp.1.1, neg_le_abs a₁, neg_le_abs a₂, le_max_left |a₁| |a₂|],
       by linarith [hp.1.2, le_abs_self a₁, le_abs_self a₂, le_max_right |a₁| |a₂|]⟩
    calc |1 + p.1| ≤ |(1 : ℝ)| + |p.1| := abs_add_le 1 p.1
      _ = 1 + |p.1| := by rw [abs_one]
      _ ≤ 1 + max |a₁| |a₂| := add_le_add_right hp1 1
  have hmul1 := (one_sub_x_holderOn_rect K).mul (contDiff1_time_holderOn_rect hum1 ht)
    h1m_bd (fun p _ => hMum p.2) (by positivity) hMum0
  have hmul2 := (one_add_x_holderOn_rect K).mul (contDiff1_time_holderOn_rect hup1 ht)
    h1p_bd (fun p _ => hMup p.2) (by positivity) hMup0
  exact ((hmul1.add hmul2).const_mul (1 / 2 : ℝ)).congr fun p _ => by
    dsimp [affineLift]; ring

lemma affineLiftDx_holderOn_rect {P : EquationData} {bm bp hm hp : Field} {Bdr : ℝ}
    (hdata : LinMeasData P bm bp hm hp Bdr) {a₁ a₂ t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    ParabolicHolderOn (affineLiftDx P) 1 (Icc a₁ a₂ ×ˢ Icc t₁ t₂) := by
  have hum1 : ContDiff ℝ 1 P.um := hdata.um_c2.of_le (by decide)
  have hup1 : ContDiff ℝ 1 P.up := hdata.up_c2.of_le (by decide)
  exact (((contDiff1_time_holderOn_rect (a₁ := a₁) (a₂ := a₂) hup1 ht).sub
    (contDiff1_time_holderOn_rect (a₁ := a₁) (a₂ := a₂) hum1 ht)).const_mul (1 / 2 : ℝ)).congr
    fun p _ => by dsimp [affineLiftDx]; ring

lemma affineLiftDt_holderOn_rect {P : EquationData} {bm bp hm hp : Field} {Bdr : ℝ}
    (hdata : LinMeasData P bm bp hm hp Bdr) {a₁ a₂ t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    ParabolicHolderOn (affineLiftDt P) 1 (Icc a₁ a₂ ×ˢ Icc t₁ t₂) := by
  let K := Icc a₁ a₂ ×ˢ Icc t₁ t₂
  have humd : ContDiff ℝ 1 (deriv P.um) := (contDiff_succ_iff_deriv.mp hdata.um_c2).2.2
  have hupd : ContDiff ℝ 1 (deriv P.up) := (contDiff_succ_iff_deriv.mp hdata.up_c2).2.2
  have hT := hdata.geometry.period_pos
  have hm1 : ContDiff ℝ 1 P.um := hdata.um_c2.of_le (by decide)
  have hp1 : ContDiff ℝ 1 P.up := hdata.up_c2.of_le (by decide)
  obtain ⟨Mum', hMum'0, hMum'⟩ := continuous_periodic_bounded hT
    (hdata.um_c2.continuous_deriv (by decide)) (periodic_deriv hm1 hdata.um_periodic)
  obtain ⟨Mup', hMup'0, hMup'⟩ := continuous_periodic_bounded hT
    (hdata.up_c2.continuous_deriv (by decide)) (periodic_deriv hp1 hdata.up_periodic)
  have h1m_bd : ∀ p ∈ K, |1 - p.1| ≤ 1 + max |a₁| |a₂| := fun p hp => by
    have hp1 : |p.1| ≤ max |a₁| |a₂| := abs_le.mpr
      ⟨by linarith [hp.1.1, neg_le_abs a₁, neg_le_abs a₂, le_max_left |a₁| |a₂|],
       by linarith [hp.1.2, le_abs_self a₁, le_abs_self a₂, le_max_right |a₁| |a₂|]⟩
    calc |1 - p.1| ≤ |(1 : ℝ)| + |p.1| := abs_sub 1 p.1
      _ = 1 + |p.1| := by rw [abs_one]
      _ ≤ 1 + max |a₁| |a₂| := add_le_add_right hp1 1
  have h1p_bd : ∀ p ∈ K, |1 + p.1| ≤ 1 + max |a₁| |a₂| := fun p hp => by
    have hp1 : |p.1| ≤ max |a₁| |a₂| := abs_le.mpr
      ⟨by linarith [hp.1.1, neg_le_abs a₁, neg_le_abs a₂, le_max_left |a₁| |a₂|],
       by linarith [hp.1.2, le_abs_self a₁, le_abs_self a₂, le_max_right |a₁| |a₂|]⟩
    calc |1 + p.1| ≤ |(1 : ℝ)| + |p.1| := abs_add_le 1 p.1
      _ = 1 + |p.1| := by rw [abs_one]
      _ ≤ 1 + max |a₁| |a₂| := add_le_add_right hp1 1
  have hmul1 := (one_sub_x_holderOn_rect K).mul (contDiff1_time_holderOn_rect humd ht)
    h1m_bd (fun p _ => hMum' p.2) (by positivity) hMum'0
  have hmul2 := (one_add_x_holderOn_rect K).mul (contDiff1_time_holderOn_rect hupd ht)
    h1p_bd (fun p _ => hMup' p.2) (by positivity) hMup'0
  exact ((hmul1.add hmul2).const_mul (1 / 2 : ℝ)).congr fun p _ => by
    dsimp [affineLiftDt]; ring

lemma affineLiftRHS_holderOn_rect {P : EquationData} {bm bp hm hp : Field} {Bdr : ℝ}
    (hdata : LinData P bm bp hm hp Bdr) (lam : ℝ) :
    ∃ η ∈ Ioo (0 : ℝ) 1,
      ∀ a₁ a₂ t₁ t₂ : ℝ, a₁ ≤ a₂ → t₁ ≤ t₂ →
        (Icc a₁ a₂ ×ˢ Icc t₁ t₂ ⊆ leftOpen P.x0 ∨ Icc a₁ a₂ ×ˢ Icc t₁ t₂ ⊆ rightOpen P.x0) →
        ParabolicHolderOn (affineLiftRHS P bm bp hm hp lam) η (Icc a₁ a₂ ×ˢ Icc t₁ t₂) := by
  obtain ⟨η, hη, hloc⟩ := hdata.local_holder
  refine ⟨η, hη, fun a₁ a₂ t₁ t₂ ha ht hside => ?_⟩
  let K := Icc a₁ a₂ ×ˢ Icc t₁ t₂
  have hdiam := rect_parabolic_diam ha ht
  have hd_h : ParabolicHolderOn (affineLift P) η K :=
    (affineLift_holderOn_rect hdata.toLinMeasData ha ht).mono_exp hη.1 hη.2.le hdiam
  have hdx_h : ParabolicHolderOn (affineLiftDx P) η K :=
    (affineLiftDx_holderOn_rect hdata.toLinMeasData ht).mono_exp hη.1 hη.2.le hdiam
  have hdt_h : ParabolicHolderOn (affineLiftDt P) η K :=
    (affineLiftDt_holderOn_rect hdata.toLinMeasData ht).mono_exp hη.1 hη.2.le hdiam
  obtain ⟨_, ⟨Mdx, hMdx0, hMdx⟩, _⟩ := affineLift_bounded_strip hdata.toLinMeasData
  have hdx_bd : ∀ p ∈ K, |affineLiftDx P p.1 p.2| ≤ Mdx := fun p _ => by
    change |affineLiftDx P 0 p.2| ≤ Mdx
    exact hMdx (0, p.2) ⟨by norm_num, mem_univ _⟩
  have hbh : ParabolicHolderOn (combinedSide P.x0 bm bp) η K ∧
      ParabolicHolderOn (combinedSide P.x0 hm hp) η K ∧
      (∀ p ∈ K, |combinedSide P.x0 bm bp p.1 p.2| ≤ Bdr) := by
    rcases hside with hL | hR
    · obtain ⟨hbm, hhm⟩ := (hloc a₁ a₂ t₁ t₂ ha ht).1 hL
      refine ⟨hbm.congr (fun p hp => (combinedSide_eq_left (hL hp)).symm),
        hhm.congr (fun p hp => (combinedSide_eq_left (hL hp)).symm), fun p hp => ?_⟩
      rw [combinedSide_eq_left (hL hp)]
      exact hdata.bm_bound p (hL hp)
    · obtain ⟨hbp, hhp⟩ := (hloc a₁ a₂ t₁ t₂ ha ht).2 hR
      refine ⟨hbp.congr (fun p hp => (combinedSide_eq_right (hR hp)).symm),
        hhp.congr (fun p hp => (combinedSide_eq_right (hR hp)).symm), fun p hp => ?_⟩
      rw [combinedSide_eq_right (hR hp)]
      exact hdata.bp_bound p (hR hp)
  exact ((hbh.2.1.sub hdt_h).sub
    (hbh.1.mul hdx_h hbh.2.2 hdx_bd hdata.Bdr_nonneg hMdx0)).sub (hd_h.const_mul lam)

end Rev129PeriodicTransmission
