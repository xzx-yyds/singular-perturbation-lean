import SingularPerturbation.SecondOrder.Rev128SecQ0TailB1A
import SingularPerturbation.SecondOrder.Rev128SecQ0TailC1

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
open ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {Qm Qp : Field}
theorem Q0_slice_contDiffAt (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {p t ξ : ℝ} (hξ : ξ ∈ layerDomain side)
    (htube : traceM P φm t < p ∧ p < traceP P φp t) :
    ContDiffAt ℝ 3 (fun z : ℝ × ℝ => Q0cand P φm φp side z.1 z.2 p) (ξ, t) := by
  have h3 : ContDiffAt ℝ 3 (fun z : ℝ × (ℝ × ℝ) => Q0cand P φm φp side z.1 z.2.1 z.2.2)
      (ξ, (t, p)) := Q0cand_contDiffAt i hξ htube
  have hemb : ContDiffAt ℝ 3 (fun z : ℝ × ℝ => (z.1, (z.2, p))) (ξ, t) := by fun_prop
  exact h3.comp (ξ, t) hemb
theorem Q0_slice_hasDerivAt (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {p t ξ : ℝ} (hξ : ξ ∈ layerDomain side)
    (htube : traceM P φm t < p ∧ p < traceP P φp t) :
    HasDerivAt (fun s => Q0cand P φm φp side ξ s p)
      ((fderiv ℝ (fun z : ℝ × ℝ => Q0cand P φm φp side z.1 z.2 p) (ξ, t)) (0, 1)) t := by
  have h3 := Q0_slice_contDiffAt i side hξ htube
  have hd : DifferentiableAt ℝ (fun z : ℝ × ℝ => Q0cand P φm φp side z.1 z.2 p) (ξ, t) :=
    h3.differentiableAt (by norm_num)
  have hcurve : HasDerivAt (fun s : ℝ => (ξ, s)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t ξ).prodMk (hasDerivAt_id t)
  have h := hd.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (ξ, s)) (x := t) hcurve
  simpa only [Function.comp_def] using h
theorem psiTilde_hasDerivAt_t (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {q t : ℝ} (hq : outer φm φp side (P.x0 t) t + q ∈ Ioo P.stateLo P.stateHi) :
    HasDerivAt (fun s => psiTilde P φm φp side q s)
      (q * ∫ x in (0 : ℝ)..1, psiIntD P φm φp side q t x) t := by
  obtain ⟨M, hM0, hM⟩ := exists_phase_t_deriv_bound i side
  have hφc : Continuous (fun s => outer φm φp side (P.x0 s) s) :=
    (outer_trace_contDiff i side).continuous
  have hev : ∀ᶠ s in 𝓝 t, outer φm φp side (P.x0 s) s + q ∈ Ioo P.stateLo P.stateHi :=
    (hφc.continuousAt.add_const q).eventually (Ioo_mem_nhds hq.1 hq.2)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  set S : Set ℝ := Metric.ball t δ with hSdef
  have hSnhds : S ∈ 𝓝 t := Metric.ball_mem_nhds t hδ
  have htS : t ∈ S := Metric.mem_ball_self hδ

  have hint : ∀ x ∈ Ι (0 : ℝ) 1, ∀ s ∈ S,
      outer φm φp side (P.x0 s) s + q * x ∈ Ioo P.stateLo P.stateHi := by
    intro x hx s hsS
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    have hsq : outer φm φp side (P.x0 s) s + q ∈ Ioo P.stateLo P.stateHi := hball hsS
    have hconv : (1 - x) * outer φm φp side (P.x0 s) s
        + x * (outer φm φp side (P.x0 s) s + q)
        = outer φm φp side (P.x0 s) s + q * x := by ring
    rw [← hconv]
    exact convex_mem_Ioo (outer_mem_Icc i side s) hsq hx.1 hx.2
  have hsl_cont : ∀ s : ℝ, Continuous (psiInt P φm φp side q s) := by
    intro s
    have hc : Continuous (fun x : ℝ => outer φm φp side (P.x0 s) s + q * x) := by fun_prop
    exact (sideCoeff_continuous i side s).comp hc
  have hslD_contOn : ContinuousOn (psiIntD P φm φp side q t) (Ι (0 : ℝ) 1) := by
    have hmap : MapsTo (fun x : ℝ => (outer φm φp side (P.x0 t) t + q * x, t))
        (Ι (0 : ℝ) 1) (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) := fun x hx =>
      ⟨Ioo_subset_Icc_self (hint x hx t htS), mem_univ t⟩
    have hcont : ContinuousOn (fun x : ℝ => (outer φm φp side (P.x0 t) t + q * x, t))
        (Ι (0 : ℝ) 1) := by fun_prop
    have hA : ContinuousOn
        (fun x => derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
          (outer φm φp side (P.x0 t) t + q * x)) (Ι (0 : ℝ) 1) := by
      refine ((coefPairU_contDiffOn i side).continuousOn.comp hcont hmap).congr (fun x hx => ?_)
      exact (coefPairU_eq_derivWithin i side (Ioo_subset_Icc_self (hint x hx t htS)) t).symm
    have hB : ContinuousOn
        (fun x => coefPairT P side (outer φm φp side (P.x0 t) t + q * x, t))
        (Ι (0 : ℝ) 1) :=
      (coefPairT_contDiffOn i side).continuousOn.comp hcont hmap
    exact (continuousOn_const.mul hA).add hB

  have hbd : ∀ x ∈ Ι (0 : ℝ) 1, ∀ s ∈ S, ‖psiIntD P φm φp side q s x‖ ≤ M := by
    intro x hx s hsS
    have hIoo := hint x hx s hsS
    have h := hM s (outer φm φp side (P.x0 s) s + q * x) (Ioo_subset_Icc_self hIoo)
    have he : psiIntD P φm φp side q s x
        = derivWithin (fun y => sideA P side y (P.x0 s) s 0) (Icc P.stateLo P.stateHi)
            (outer φm φp side (P.x0 s) s + q * x)
          * deriv (fun s' => outer φm φp side (P.x0 s') s') s
          + coefPairT P side (outer φm φp side (P.x0 s) s + q * x, s) := by
      simp only [psiIntD, phaseDrift, mul_comm]
    rw [he, Real.norm_eq_abs]
    exact h
  have hdiff : ∀ᵐ x ∂volume, x ∈ Ι (0 : ℝ) 1 →
      ∀ s ∈ S, HasDerivAt (fun s' => psiInt P φm φp side q s' x)
        (psiIntD P φm φp side q s x) s := by
    filter_upwards with x hx s hsS
    exact coefSlice_hasDerivAt i side (hint x hx s hsS)
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := (0 : ℝ)) (b := 1) (μ := volume) (x₀ := t) (s := S)
    (F := psiInt P φm φp side q) (F' := psiIntD P φm φp side q)
    (bound := fun _ => M) hSnhds
    (Eventually.of_forall fun s => ((hsl_cont s).aestronglyMeasurable).restrict)
    ((hsl_cont t).intervalIntegrable 0 1)
    (hslD_contOn.aestronglyMeasurable measurableSet_uIoc)
    (Filter.Eventually.of_forall hbd)
    intervalIntegrable_const
    hdiff

  have hfun : (fun s => psiTilde P φm φp side q s)
      = fun s => q * ∫ x in (0 : ℝ)..1, psiInt P φm φp side q s x :=
    psiTilde_fun_eq side q
  have hderiv : HasDerivAt (fun s => psiTilde P φm φp side q s)
      (q * ∫ x in (0 : ℝ)..1, psiIntD P φm φp side q t x) t := by
    rw [hfun]
    exact hmain.2.const_mul q
  exact hderiv
theorem coefStaircase (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {q t : ℝ}
    (hq : outer φm φp side (P.x0 t) t + q ∈ Ioo P.stateLo P.stateHi) :
    (∫ x in (0 : ℝ)..1, coefPair P side (outer φm φp side (P.x0 t) t + q * x, t))
      + q * ∫ x in (0 : ℝ)..1, x * coefPairU P side (outer φm φp side (P.x0 t) t + q * x, t)
      = coefPair P side (outer φm φp side (P.x0 t) t + q, t) := by
  set u : ℝ := outer φm φp side (P.x0 t) t with hudef
  have huIcc : u ∈ Icc P.stateLo P.stateHi := outer_mem_Icc i side t
  have hIcc : ∀ x ∈ uIcc (0 : ℝ) 1, u + q * x ∈ Icc P.stateLo P.stateHi := by
    intro x hx
    have h0 : (0 : ℝ) ≤ x := by
      rcases mem_uIcc.mp hx with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1
      · linarith
    have h1 : x ≤ 1 := by
      rcases mem_uIcc.mp hx with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2
      · linarith
    rcases eq_or_lt_of_le h0 with hx0 | hx0
    · rw [← hx0]
      simpa using huIcc
    · have hconv : (1 - x) * u + x * (u + q) = u + q * x := by ring
      rw [← hconv]
      exact Ioo_subset_Icc_self (convex_mem_Ioo huIcc hq hx0 h1)
  have hIoo : ∀ x ∈ Ioo (0 : ℝ) 1, u + q * x ∈ Ioo P.stateLo P.stateHi := by
    intro x hx
    have hconv : (1 - x) * u + x * (u + q) = u + q * x := by ring
    rw [← hconv]
    exact convex_mem_Ioo huIcc hq hx.1 hx.2.le
  have hdiff : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun x' => coefPair P side (u + q * x', t))
        (q * coefPairU P side (u + q * x, t)) x := by
    intro x hx
    have hI := hIoo x hx
    have hmem : Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ) ∈ 𝓝 (u + q * x, t) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod (Icc_mem_nhds hI.1 hI.2) univ_mem
    have hcd : ContDiffAt ℝ 3 (coefPair P side) (u + q * x, t) :=
      (coefPair_contDiffOn i side).contDiffAt hmem
    have hF : HasFDerivAt (coefPair P side) (fderiv ℝ (coefPair P side) (u + q * x, t))
        (u + q * x, t) := (hcd.differentiableAt (by norm_num)).hasFDerivAt
    have hcurve : HasDerivAt (fun x' : ℝ => (u + q * x', t)) ((q, 0)) x := by
      have h := (((hasDerivAt_id x).const_mul q).const_add u).prodMk (hasDerivAt_const x t)
      simpa using h
    have hcomp := hF.comp_hasDerivAt (f := fun x' : ℝ => (u + q * x', t)) (x := x) hcurve
    have hL0 : fderiv ℝ (coefPair P side) (u + q * x, t) (1, 0)
        = coefPairU P side (u + q * x, t) := by
      rw [← fderivWithin_of_mem_nhds hmem]
      rfl
    have hpair : ((q, 0) : ℝ × ℝ) = q • (1, 0) + (0 : ℝ) • (0, 1) := by ext <;> simp
    rw [hpair, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hL0] at hcomp
    simpa only [Function.comp_def, zero_mul, add_zero] using hcomp

  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun x' => x' * coefPair P side (u + q * x', t))
        (coefPair P side (u + q * x, t)
          + x * (q * coefPairU P side (u + q * x, t))) x :=
    fun x hx => ((hasDerivAt_id x).mul (hdiff x hx)).congr_deriv (by simp only [id]; ring)

  have hmapU : MapsTo (fun x' : ℝ => (u + q * x', t)) (uIcc (0 : ℝ) 1)
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) := fun x' hx' => ⟨hIcc x' hx', mem_univ t⟩
  have hcurveCont : ContinuousOn (fun x' : ℝ => (u + q * x', t)) (uIcc (0 : ℝ) 1) := by fun_prop
  have hpCont : ContinuousOn (fun x' => coefPair P side (u + q * x', t)) (uIcc (0 : ℝ) 1) :=
    (coefPair_contDiffOn i side).continuousOn.comp hcurveCont hmapU
  have hUCont : ContinuousOn (fun x' => coefPairU P side (u + q * x', t)) (uIcc (0 : ℝ) 1) :=
    (coefPairU_contDiffOn i side).continuousOn.comp hcurveCont hmapU
  have hprim_cont : ContinuousOn (fun x' => x' * coefPair P side (u + q * x', t))
      (uIcc (0 : ℝ) 1) := continuous_id.continuousOn.mul hpCont
  have hd_cont : ContinuousOn (fun x => coefPair P side (u + q * x, t)
      + x * (q * coefPairU P side (u + q * x, t))) (uIcc (0 : ℝ) 1) :=
    hpCont.add (continuous_id.continuousOn.mul (continuousOn_const.mul hUCont))
  have hint : IntervalIntegrable (fun x => coefPair P side (u + q * x, t)
      + x * (q * coefPairU P side (u + q * x, t))) volume 0 1 :=
    hd_cont.intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := (0 : ℝ)) (b := 1)
    (by norm_num)
    (by simpa only [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using hprim_cont) hderiv hint
  have hsplit : (∫ x in (0 : ℝ)..1, coefPair P side (u + q * x, t))
      + q * ∫ x in (0 : ℝ)..1, x * coefPairU P side (u + q * x, t)
      = ∫ x in (0 : ℝ)..1, (coefPair P side (u + q * x, t)
          + x * (q * coefPairU P side (u + q * x, t))) := by
    have h2 : IntervalIntegrable (fun x' => q * (x' * coefPairU P side (u + q * x', t)))
        volume 0 1 :=
      (continuous_id.continuousOn.mul hUCont).intervalIntegrable.const_mul q
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hpCont.intervalIntegrable h2]
    congr 1
    funext x
    ring
  rw [hsplit, hFTC]
  simp only [hudef]
  ring
end Rev128SecondOrderBarrier
