import SingularPerturbation.SecondOrder.Rev128SecQ0FullNine

open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstJet DiplomPhysical.Pullback.FirstMatch
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder FullJets Nine MassBounds
namespace Tail20
theorem variation_segment (s : Side) {U H A R : ℝ → ℝ}
    (hu : ∀ y ∈ layerDomain s, HasDerivWithinAt U (A y * U y + R y) (layerDomain s) y)
    (hh : ∀ y ∈ layerDomain s, HasDerivWithinAt H (A y * H y) (layerDomain s) y)
    (hn : ∀ y ∈ layerDomain s, H y ≠ 0) (hc : ContinuousOn R (layerDomain s))
    {x : ℝ} (hx : x ∈ layerDomain s) :
    U x = H x * (U 0 / H 0 + ∫ y in (0:ℝ)..x, R y / H y) := by
  let J := layerDomain s
  have hd y (hy : y ∈ J) : HasDerivWithinAt (fun y => U y / H y) (R y / H y) J y := by
    apply ((hu y hy).div (hh y hy) (hn y hy)).congr_deriv
    field_simp [hn y hy]; ring
  have hcH : ContinuousOn H J := fun y hy => (hh y hy).continuousWithinAt
  have hsub := layerPath_sub s hx
  have hI := intervalIntegral.integral_eq_sub_of_hasDeriv_right (a := 0) (b := x)
    (f := fun y => U y / H y) (f' := fun y => R y / H y)
    ((show ContinuousOn (fun y => U y / H y) J from fun y hy => (hd y hy).continuousWithinAt).mono hsub)
    (fun y hy => by
      have hy' : y ∈ interior (uIcc 0 x) := by simpa [uIcc] using hy
      have hyJ := hsub (interior_subset hy')
      exact ((hd y hyJ).hasDerivAt (mem_of_superset (mem_interior_iff_mem_nhds.mp hy') hsub)).hasDerivWithinAt)
    (((hc.div hcH hn).mono hsub).intervalIntegrable)
  rw [hI]; field_simp [hn x hx,hn 0 (layerDomain_zero s)]; ring
theorem segment_hasDerivAt {f g : ℝ → ℝ → ℝ} {a b t M : ℝ} {S : Set ℝ}
    (hs : S ∈ 𝓝 t) (hf : ∀ v ∈ S, ContinuousOn (f v) (uIcc a b))
    (hg : ContinuousOn (g t) (uIcc a b))
    (hb : ∀ v ∈ S, ∀ y ∈ uIcc a b, |g v y| ≤ M)
    (hd : ∀ v ∈ S, ∀ y ∈ uIcc a b, HasDerivAt (fun u => f u y) (g v y) v) :
    HasDerivAt (fun u => ∫ y in a..b, f u y) (∫ y in a..b, g t y) t := by
  have hi : Ι a b ⊆ uIcc a b := Ioc_subset_Icc_self
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := S) (bound := fun _ => M)
    hs (Filter.mem_of_superset hs (fun v hv => ((hf v hv).mono hi).aestronglyMeasurable measurableSet_uIoc))
    ((hf t (mem_of_mem_nhds hs)).intervalIntegrable) ((hg.mono hi).aestronglyMeasurable measurableSet_uIoc)
    (Filter.Eventually.of_forall fun y hy v hv => by simpa only [Real.norm_eq_abs] using hb v hv y (hi hy))
    intervalIntegrable_const (Filter.Eventually.of_forall fun y hy v hv => hd v hv y (hi hy))).2
theorem variation_time {u h c : ℝ → ℝ} {t dh dc : ℝ} {g dg : ℝ → ℝ → ℝ} {x M : ℝ} {S : Set ℝ}
    (he : u =ᶠ[𝓝 t] fun v => h v * (c v + ∫ y in (0:ℝ)..x, g v y))
    (hh : HasDerivAt h dh t) (hc : HasDerivAt c dc t) (hs : S ∈ 𝓝 t)
    (hg : ∀ v ∈ S, ContinuousOn (g v) (uIcc 0 x)) (hdg : ContinuousOn (dg t) (uIcc 0 x))
    (hb : ∀ v ∈ S, ∀ y ∈ uIcc 0 x, |dg v y| ≤ M)
    (hd : ∀ v ∈ S, ∀ y ∈ uIcc 0 x, HasDerivAt (fun w => g w y) (dg v y) v) :
    HasDerivAt u (dh * (c t + ∫ y in (0:ℝ)..x, g t y) + h t * (dc + ∫ y in (0:ℝ)..x, dg t y)) t :=
  (hh.mul (hc.add (segment_hasDerivAt hs hg hdg hb hd))).congr_of_eventuallyEq he
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
variable (i : SecondBarrierInputsSimple P φm φp p₀ E)
noncomputable def prim (P : EquationData) (j : ℝ × ℝ → ℝ) (z : ℝ × ℝ) := ∫ y in P.stateLo..z.1, j (y,z.2)
include i in
theorem prim_sp {n : ℕ} {j : ℝ × ℝ → ℝ} (hj : SP P n j) : SP P n (prim P j) := by
  constructor
  · exact MatchingIntegral.state_primitive n (stateLo_lt_stateHi i) (f := fun y t => j (y,t)) hj.cd
  · intro z hz
    change (∫ y in P.stateLo..z.1+0, j (y,z.2+P.T)) = _
    rw [add_zero]; apply intervalIntegral.integral_congr
    intro y hy
    have hy' := uIcc_subset_Icc (show P.stateLo ∈ Icc P.stateLo P.stateHi from ⟨le_rfl,(stateLo_lt_stateHi i).le⟩) hz.1 hy
    simpa using hj.per (y,z.2) ⟨hy',mem_univ _⟩
include i in
theorem prim_ju {n : ℕ} {j : ℝ × ℝ → ℝ} (hj : SP P (n+1) j) {u t : ℝ} (hu : u ∈ Icc P.stateLo P.stateHi) : ju P (prim P j) (u,t) = j (u,t) := by
  let I := Icc P.stateLo P.stateHi
  let c := fun v => (projIcc _ _ (stateLo_lt_stateHi i).le v : ℝ)
  have hc : Continuous c := continuous_subtype_val.comp (continuous_projIcc (h := (stateLo_lt_stateHi i).le))
  have eq v (hv : v ∈ I) : c v = v := congrArg Subtype.val (projIcc_of_mem (stateLo_lt_stateHi i).le hv)
  have lo : P.stateLo ∈ I := ⟨le_rfl,(stateLo_lt_stateHi i).le⟩
  have hd : Continuous (fun v => j (c v,t)) := hj.cd.continuousOn.comp_continuous (hc.prodMk continuous_const) (fun v => ⟨(projIcc _ _ (stateLo_lt_stateHi i).le v).property,mem_univ _⟩)
  have H := intervalIntegral.integral_hasDerivAt_right (a := P.stateLo) (b := u) (hd.intervalIntegrable _ _) hd.stronglyMeasurable.stronglyMeasurableAtFilter hd.continuousAt
  rw [eq u hu] at H
  have e v (hv : v ∈ I) : prim P j (v,t) = ∫ y in P.stateLo..v, j (c y,t) := intervalIntegral.integral_congr fun y hy => by rw [eq y (uIcc_subset_Icc lo hv hy)]
  have d' := (H.hasDerivWithinAt.congr e (e u hu)).derivWithin (uniqueDiffOn_Icc (stateLo_lt_stateHi i) u hu)
  have h := fderivWithin_prod_apply_one_zero (S := (univ : Set ℝ)) hu (mem_univ t) (uniqueDiffOn_Icc (stateLo_lt_stateHi i) u hu)
    ((prim_sp i hj).cd.differentiableOn (by simp) (u,t) ⟨hu,mem_univ _⟩)
  exact h.symm.trans d'
include i in
theorem prim_jt {n : ℕ} {j : ℝ × ℝ → ℝ} (hj : SP P (n+1) j) {u t : ℝ} (hu : u ∈ Icc P.stateLo P.stateHi) : jt P (prim P j) (u,t) = prim P (jt P j) (u,t) := by
  have hs : uIcc P.stateLo u ⊆ Icc P.stateLo P.stateHi := uIcc_subset_Icc ⟨le_rfl,(stateLo_lt_stateHi i).le⟩ hu
  have cc {k : ℕ} {f : ℝ × ℝ → ℝ} (hf : SP P k f) (v : ℝ) : ContinuousOn (fun y => f (y,v)) (uIcc P.stateLo u) :=
    hf.cd.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun _ hy => ⟨hs hy,mem_univ _⟩
  obtain ⟨M,_,b⟩ := (hj.dir i (0,1)).bound i
  have d := segment_hasDerivAt (f := fun v y => j (y,v)) (g := fun v y => jt P j (y,v)) (t := t) (S := univ) univ_mem (fun v _ => cc hj v) (cc (hj.dir i (0,1)) t)
    (fun v _ y hy => b y (hs hy) v) (fun v _ y hy => by
      have h := closed_chain (j := j) (w := fun _ => y) (fun _ => hs hy) (hj.cd.of_le (m := 1) (by norm_cast; omega)) (hasDerivAt_const v y)
      simpa only [mul_zero,zero_add] using h)
  have h := closed_chain (j := prim P j) (w := fun _ => u) (fun _ => hu) ((prim_sp i hj).cd.of_le (m := 1) (by norm_cast; omega)) (hasDerivAt_const t u)
  change dirK P (prim P j) (0,1) (u,t) = ∫ y in P.stateLo..u, jt P j (y,t)
  simpa only [mul_zero,zero_add] using h.unique d
end Tail20
end Rev128SecondOrderBarrier
