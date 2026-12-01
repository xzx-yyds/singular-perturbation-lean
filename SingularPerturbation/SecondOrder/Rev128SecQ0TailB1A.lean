import SingularPerturbation.SecondOrder.Rev128SecFamRatio
import SingularPerturbation.SecondOrder.Rev128SecQ0TailB1Prep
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
noncomputable def psiTilde (P : EquationData) (φm φp : Field) (side : Side) : ℝ → ℝ → ℝ :=
  fun q t => ∫ v in (outer φm φp side (P.x0 t) t)..(outer φm φp side (P.x0 t) t + q),
    sideCoeff P side t v
theorem psiTilde_eq_mul (side : Side) (q t : ℝ) :
    psiTilde P φm φp side q t
      = q * ∫ x in (0 : ℝ)..1,
          sideCoeff P side t (outer φm φp side (P.x0 t) t + q * x) := by
  have h := intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1)
    (f := fun v => sideCoeff P side t v) (c := q) (d := outer φm φp side (P.x0 t) t)
  rw [show outer φm φp side (P.x0 t) t + q * 0 = outer φm φp side (P.x0 t) t from by ring,
    show outer φm φp side (P.x0 t) t + q * 1 = outer φm φp side (P.x0 t) t + q from by ring] at h
  simpa only [psiTilde, smul_eq_mul] using h.symm
theorem psiTilde_fun_eq (side : Side) (q : ℝ) :
    (fun t => psiTilde P φm φp side q t)
      = fun t => q * ∫ x in (0 : ℝ)..1,
          sideCoeff P side t (outer φm φp side (P.x0 t) t + q * x) :=
  funext (psiTilde_eq_mul (P := P) (φm := φm) (φp := φp) side q)
theorem convex_mem_Ioo {a b l r : ℝ} (ha : a ∈ Icc l r) (hb : b ∈ Ioo l r)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    (1 - c) * a + c * b ∈ Ioo l r := by
  have h1 : 0 ≤ 1 - c := by linarith
  constructor
  · have hA : (1 - c) * l ≤ (1 - c) * a := mul_le_mul_of_nonneg_left ha.1 h1
    have hB : c * l < c * b := mul_lt_mul_of_pos_left hb.1 hc0
    nlinarith [hA, hB]
  · have hA : (1 - c) * a ≤ (1 - c) * r := mul_le_mul_of_nonneg_left ha.2 h1
    have hB : c * b < c * r := mul_lt_mul_of_pos_left hb.2 hc0
    nlinarith [hA, hB]
theorem outer_mem_Icc (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ) :
    outer φm φp side (P.x0 t) t ∈ Icc P.stateLo P.stateHi := by
  cases side
  · exact rangeM i t
  · exact rangeP i t
theorem coefSlice_hasDerivAt_gen (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {w : ℝ → ℝ} {w' s : ℝ} (hw : w s ∈ Ioo P.stateLo P.stateHi) (hw' : HasDerivAt w w' s) :
    HasDerivAt (fun s' => sideCoeff P side s' (w s'))
      (w' * derivWithin (fun y => sideA P side y (P.x0 s) s 0) (Icc P.stateLo P.stateHi) (w s)
        + coefPairT P side (w s, s)) s := by
  have hwIcc : w s ∈ Icc P.stateLo P.stateHi := Ioo_subset_Icc_self hw
  have hmem : Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ) ∈ 𝓝 (w s, s) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Icc_mem_nhds hw.1 hw.2) univ_mem
  have hcd : ContDiffAt ℝ 3 (coefPair P side) (w s, s) :=
    (coefPair_contDiffOn i side).contDiffAt hmem
  have hF : HasFDerivAt (coefPair P side) (fderiv ℝ (coefPair P side) (w s, s)) (w s, s) :=
    (hcd.differentiableAt (by norm_num)).hasFDerivAt
  have hcurve : HasDerivAt (fun s' => (w s', s')) (w', (1 : ℝ)) s :=
    hw'.prodMk (hasDerivAt_id s)
  have hcomp := hF.comp_hasDerivAt (f := fun s' => (w s', s')) (x := s) hcurve
  have hev : (fun s' => coefPair P side (w s', s'))
      =ᶠ[𝓝 s] (fun s' => sideCoeff P side s' (w s')) := by
    filter_upwards [hw'.continuousAt.eventually (Icc_mem_nhds hw.1 hw.2)] with s' hs'
    exact coefPair_eq_sideCoeff P side hs'
  have hcomp' := hcomp.congr_of_eventuallyEq hev.symm
  have hL0 : fderiv ℝ (coefPair P side) (w s, s) (1, 0)
      = derivWithin (fun y => sideA P side y (P.x0 s) s 0) (Icc P.stateLo P.stateHi) (w s) := by
    rw [← fderivWithin_of_mem_nhds hmem, ← coefPairU_eq_derivWithin i side hwIcc s]
    rfl
  have hL1 : fderiv ℝ (coefPair P side) (w s, s) (0, 1)
      = coefPairT P side (w s, s) := by
    rw [← fderivWithin_of_mem_nhds hmem]
    rfl
  have hpair : (w', (1 : ℝ)) = w' • (1, 0) + (0, 1) := by
    ext <;> simp
  rw [hpair, map_add, map_smul, smul_eq_mul, hL0, hL1] at hcomp'
  exact hcomp'
noncomputable def phaseDrift (P : EquationData) (φm φp : Field) (side : Side)
    (q x τ : ℝ) : ℝ :=
  deriv (fun s => outer φm φp side (P.x0 s) s) x
    * derivWithin (fun y => sideA P side y (P.x0 x) x 0) (Icc P.stateLo P.stateHi)
        (outer φm φp side (P.x0 x) x + q * τ)
  + coefPairT P side (outer φm φp side (P.x0 x) x + q * τ, x)
theorem coefSlice_hasDerivAt (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {q τ x : ℝ}
    (hu : outer φm φp side (P.x0 x) x + q * τ ∈ Ioo P.stateLo P.stateHi) :
    HasDerivAt (fun x' => sideCoeff P side x' (outer φm φp side (P.x0 x') x' + q * τ))
      (phaseDrift P φm φp side q x τ) x := by
  refine coefSlice_hasDerivAt_gen i side (w := fun s => outer φm φp side (P.x0 s) s + q * τ)
    (w' := deriv (fun s => outer φm φp side (P.x0 s) s) x) hu ?_
  exact (((outer_trace_contDiff i side).differentiable (by norm_num) x).hasDerivAt).add_const (q * τ)
noncomputable def psiInt (P : EquationData) (φm φp : Field) (side : Side) (q s x : ℝ) : ℝ :=
  sideCoeff P side s (outer φm φp side (P.x0 s) s + q * x)
noncomputable def psiIntD (P : EquationData) (φm φp : Field) (side : Side) (q s x : ℝ) : ℝ :=
  phaseDrift P φm φp side q s x
noncomputable def phiInt (P : EquationData) (φm φp : Field) (side : Side) (u s x : ℝ) : ℝ :=
  sideCoeff P side s ((1 - x) * outer φm φp side (P.x0 s) s + x * u)
noncomputable def phiIntD (P : EquationData) (φm φp : Field) (side : Side) (u s x : ℝ) : ℝ :=
  ((1 - x) * deriv (fun s' => outer φm φp side (P.x0 s') s') s)
      * derivWithin (fun y => sideA P side y (P.x0 s) s 0) (Icc P.stateLo P.stateHi)
          ((1 - x) * outer φm φp side (P.x0 s) s + x * u)
    + coefPairT P side ((1 - x) * outer φm φp side (P.x0 s) s + x * u, s)
theorem exists_psiTilde_t_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q t,
      outer φm φp side (P.x0 t) t + q ∈ Ioo P.stateLo P.stateHi →
        |deriv (fun s => psiTilde P φm φp side q s) t| ≤ M * |q| := by
  obtain ⟨M, hM0, hM⟩ := exists_phase_t_deriv_bound i side
  refine ⟨M, hM0, fun q t hq => ?_⟩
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
  have hI : |∫ x in (0 : ℝ)..1, psiIntD P φm φp side q t x| ≤ M := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := psiIntD P φm φp side q t) (C := M) (a := (0 : ℝ)) (b := 1)
      (fun x hx => by simpa only [Real.norm_eq_abs] using hbd x hx t htS)
    calc |∫ x in (0 : ℝ)..1, psiIntD P φm φp side q t x| = ‖∫ x in (0 : ℝ)..1, psiIntD P φm φp side q t x‖ := by
          rw [Real.norm_eq_abs]
      _ ≤ M * |(1 : ℝ) - 0| := h
      _ = M := by norm_num
  rw [hderiv.deriv, abs_mul]
  calc |q| * |∫ x in (0 : ℝ)..1, psiIntD P φm φp side q t x| ≤ |q| * M :=
        mul_le_mul_of_nonneg_left hI (abs_nonneg q)
    _ = M * |q| := mul_comm _ _
theorem exists_phi_t_deriv_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∃ MΦ : ℝ, 0 ≤ MΦ ∧ ∀ u t, u ∈ Ioo P.stateLo P.stateHi →
      |deriv (fun s => ∫ v in (outer φm φp side (P.x0 s) s)..u, sideCoeff P side s v) t| ≤ MΦ := by
  obtain ⟨M0, hM00, hM0b⟩ := exists_coef_value_bound i side
  obtain ⟨M1, hM10, hM1b⟩ := exists_coef_deriv_bound i side
  obtain ⟨MT, hMT0, hMTb⟩ := exists_coef_t_bound i side
  obtain ⟨Mf, hMf0, hMf⟩ := exists_outer_deriv_bound i side
  have hφc : Continuous (fun s => outer φm φp side (P.x0 s) s) :=
    (outer_trace_contDiff i side).continuous
  have hL0 : 0 ≤ P.stateHi - P.stateLo := by
    linarith [stateLo_lt_stateHi (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i]
  refine ⟨Mf * M0 + (P.stateHi - P.stateLo) * (Mf * M1 + MT), by positivity, fun u t hu => ?_⟩

  have hsubst : ∀ s : ℝ, (∫ v in (outer φm φp side (P.x0 s) s)..u, sideCoeff P side s v)
      = (u - outer φm φp side (P.x0 s) s)
        * ∫ x in (0 : ℝ)..1,
            sideCoeff P side s ((1 - x) * outer φm φp side (P.x0 s) s + x * u) := by
    intro s
    have h := intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1)
      (f := fun v => sideCoeff P side s v) (c := u - outer φm φp side (P.x0 s) s)
      (d := outer φm φp side (P.x0 s) s)
    rw [show outer φm φp side (P.x0 s) s
          + (u - outer φm φp side (P.x0 s) s) * 0 = outer φm φp side (P.x0 s) s from by ring,
      show outer φm φp side (P.x0 s) s
          + (u - outer φm φp side (P.x0 s) s) * 1 = u from by ring] at h
    have heq : (∫ x in (0 : ℝ)..1, sideCoeff P side s
          (outer φm φp side (P.x0 s) s + (u - outer φm φp side (P.x0 s) s) * x))
        = ∫ x in (0 : ℝ)..1, sideCoeff P side s
          ((1 - x) * outer φm φp side (P.x0 s) s + x * u) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      rw [show outer φm φp side (P.x0 s) s + (u - outer φm φp side (P.x0 s) s) * x
          = (1 - x) * outer φm φp side (P.x0 s) s + x * u from by ring]
    rw [heq] at h
    simpa only [smul_eq_mul] using h.symm
  have hint : ∀ x ∈ Ι (0 : ℝ) 1, ∀ s : ℝ,
      (1 - x) * outer φm φp side (P.x0 s) s + x * u ∈ Ioo P.stateLo P.stateHi := by
    intro x hx s
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    exact convex_mem_Ioo (outer_mem_Icc i side s) hu hx.1 hx.2
  have hsl_cont : ∀ s : ℝ, Continuous (phiInt P φm φp side u s) := by
    intro s
    have hc : Continuous (fun x : ℝ => (1 - x) * outer φm φp side (P.x0 s) s + x * u) := by
      fun_prop
    exact (sideCoeff_continuous i side s).comp hc
  have hslD_contOn : ContinuousOn (phiIntD P φm φp side u t) (Ι (0 : ℝ) 1) := by
    have hmap : MapsTo (fun x : ℝ => ((1 - x) * outer φm φp side (P.x0 t) t + x * u, t))
        (Ι (0 : ℝ) 1) (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) := fun x hx =>
      ⟨Ioo_subset_Icc_self (hint x hx t), mem_univ t⟩
    have hcont : ContinuousOn (fun x : ℝ => ((1 - x) * outer φm φp side (P.x0 t) t + x * u, t))
        (Ι (0 : ℝ) 1) := by fun_prop
    have hA : ContinuousOn
        (fun x => derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
          ((1 - x) * outer φm φp side (P.x0 t) t + x * u)) (Ι (0 : ℝ) 1) := by
      refine ((coefPairU_contDiffOn i side).continuousOn.comp hcont hmap).congr (fun x hx => ?_)
      exact (coefPairU_eq_derivWithin i side (Ioo_subset_Icc_self (hint x hx t)) t).symm
    have hB : ContinuousOn
        (fun x => coefPairT P side ((1 - x) * outer φm φp side (P.x0 t) t + x * u, t))
        (Ι (0 : ℝ) 1) :=
      (coefPairT_contDiffOn i side).continuousOn.comp hcont hmap
    have hC : ContinuousOn
        (fun x => (1 - x) * deriv (fun s' => outer φm φp side (P.x0 s') s') t) (Ι (0 : ℝ) 1) := by
      fun_prop
    exact (hC.mul hA).add hB
  have hbd : ∀ x ∈ Ι (0 : ℝ) 1, ∀ s : ℝ, ‖phiIntD P φm φp side u s x‖ ≤ Mf * M1 + MT := by
    intro x hx s
    have hx' : x ∈ Ioc (0 : ℝ) 1 := by
      rwa [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    have hIoo := hint x hx s
    have hD : |derivWithin (fun y => sideA P side y (P.x0 s) s 0) (Icc P.stateLo P.stateHi)
        ((1 - x) * outer φm φp side (P.x0 s) s + x * u)| ≤ M1 :=
      hM1b s _ (Ioo_subset_Icc_self hIoo)
    have hT : |coefPairT P side ((1 - x) * outer φm φp side (P.x0 s) s + x * u, s)| ≤ MT :=
      hMTb s _ (Ioo_subset_Icc_self hIoo)
    have hf' : |deriv (fun s' => outer φm φp side (P.x0 s') s') s| ≤ Mf := hMf s
    have h1x : |1 - x| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hx'.1, hx'.2]
    rw [phiIntD, Real.norm_eq_abs]
    calc |((1 - x) * deriv (fun s' => outer φm φp side (P.x0 s') s') s)
          * derivWithin (fun y => sideA P side y (P.x0 s) s 0) (Icc P.stateLo P.stateHi)
              ((1 - x) * outer φm φp side (P.x0 s) s + x * u)
          + coefPairT P side ((1 - x) * outer φm φp side (P.x0 s) s + x * u, s)|
        ≤ |((1 - x) * deriv (fun s' => outer φm φp side (P.x0 s') s') s)
            * derivWithin (fun y => sideA P side y (P.x0 s) s 0) (Icc P.stateLo P.stateHi)
                ((1 - x) * outer φm φp side (P.x0 s) s + x * u)|
          + |coefPairT P side ((1 - x) * outer φm φp side (P.x0 s) s + x * u, s)| :=
          abs_add_le _ _
      _ ≤ Mf * M1 + MT := by
          rw [abs_mul, abs_mul]
          refine add_le_add ?_ hT
          have hstep : |1 - x| * |deriv (fun s' => outer φm φp side (P.x0 s') s') s|
              ≤ 1 * Mf :=
            mul_le_mul h1x hf' (abs_nonneg _) (by norm_num)
          calc |1 - x| * |deriv (fun s' => outer φm φp side (P.x0 s') s') s|
                * |derivWithin (fun y => sideA P side y (P.x0 s) s 0) (Icc P.stateLo P.stateHi)
                    ((1 - x) * outer φm φp side (P.x0 s) s + x * u)|
              ≤ (1 * Mf) * M1 := mul_le_mul hstep hD (abs_nonneg _) (by positivity)
            _ = Mf * M1 := by ring
  have hdiff : ∀ᵐ x ∂volume, x ∈ Ι (0 : ℝ) 1 →
      ∀ s ∈ (univ : Set ℝ), HasDerivAt (fun s' => phiInt P φm φp side u s' x)
        (phiIntD P φm φp side u s x) s := by
    filter_upwards with x hx s _
    exact coefSlice_hasDerivAt_gen i side (w := fun s' => (1 - x) * outer φm φp side (P.x0 s') s' + x * u)
      (w' := (1 - x) * deriv (fun s' => outer φm φp side (P.x0 s') s') s) (hint x hx s)
      ((((outer_trace_contDiff i side).differentiable (by norm_num) s).hasDerivAt).const_mul (1 - x)
        |>.add_const (x * u))
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := (0 : ℝ)) (b := 1) (μ := volume) (x₀ := t) (s := (univ : Set ℝ))
    (F := phiInt P φm φp side u) (F' := phiIntD P φm φp side u)
    (bound := fun _ => Mf * M1 + MT) univ_mem
    (Eventually.of_forall fun s => ((hsl_cont s).aestronglyMeasurable).restrict)
    ((hsl_cont t).intervalIntegrable 0 1)
    (hslD_contOn.aestronglyMeasurable measurableSet_uIoc)
    (Filter.Eventually.of_forall (fun x hx s _ => hbd x hx s))
    intervalIntegrable_const
    hdiff

  have hpre : HasDerivAt (fun s => u - outer φm φp side (P.x0 s) s)
      (- deriv (fun s => outer φm φp side (P.x0 s) s) t) t :=
    (((outer_trace_contDiff i side).differentiable (by norm_num) t).hasDerivAt).const_sub u
  have hprod := hpre.mul hmain.2
  have hfun : (fun s => ∫ v in (outer φm φp side (P.x0 s) s)..u, sideCoeff P side s v)
      = fun s => (u - outer φm φp side (P.x0 s) s) * ∫ x in (0 : ℝ)..1,
          phiInt P φm φp side u s x := by
    funext s
    exact hsubst s
  have hfun' : ((fun s => u - outer φm φp side (P.x0 s) s)
        * fun x => ∫ y in (0 : ℝ)..1, phiInt P φm φp side u x y)
      =ᶠ[𝓝 t] (fun s => ∫ v in (outer φm φp side (P.x0 s) s)..u, sideCoeff P side s v) :=
    Filter.EventuallyEq.of_eq (funext fun s => by
      show (u - outer φm φp side (P.x0 s) s) * ∫ y in (0 : ℝ)..1, phiInt P φm φp side u s y
        = ∫ v in (outer φm φp side (P.x0 s) s)..u, sideCoeff P side s v
      exact (hsubst s).symm)
  have hderiv := hprod.congr_of_eventuallyEq hfun'.symm
  rw [hderiv.deriv]
  have hface : |u - outer φm φp side (P.x0 t) t| ≤ P.stateHi - P.stateLo := by
    have h1 : outer φm φp side (P.x0 t) t ∈ Icc P.stateLo P.stateHi := outer_mem_Icc i side t
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, hu.1, hu.2]
  have hI1 : |∫ x in (0 : ℝ)..1, phiInt P φm φp side u t x| ≤ M0 := by
    have hb : ∀ x ∈ Ι (0 : ℝ) 1, ‖phiInt P φm φp side u t x‖ ≤ M0 := by
      intro x hx
      have hIoo := hint x hx t
      have hAb := hM0b t ((1 - x) * outer φm φp side (P.x0 t) t + x * u)
        (Ioo_subset_Icc_self hIoo)
      have he : sideCoeff P side t ((1 - x) * outer φm φp side (P.x0 t) t + x * u)
          = sideA P side ((1 - x) * outer φm φp side (P.x0 t) t + x * u) (P.x0 t) t 0 :=
        sideCoeff_eq_sideA (Ioo_subset_Icc_self hIoo)
      rw [phiInt, he, Real.norm_eq_abs]
      exact hAb
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := phiInt P φm φp side u t) (C := M0) (a := (0 : ℝ)) (b := 1) hb
    calc |∫ x in (0 : ℝ)..1, phiInt P φm φp side u t x|
        = ‖∫ x in (0 : ℝ)..1, phiInt P φm φp side u t x‖ := by rw [Real.norm_eq_abs]
      _ ≤ M0 * |(1 : ℝ) - 0| := h
      _ = M0 := by norm_num
  have hI2 : |∫ x in (0 : ℝ)..1, phiIntD P φm φp side u t x| ≤ Mf * M1 + MT := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := phiIntD P φm φp side u t) (C := Mf * M1 + MT) (a := (0 : ℝ)) (b := 1)
      (fun x hx => by simpa only [Real.norm_eq_abs] using hbd x hx t)
    calc |∫ x in (0 : ℝ)..1, phiIntD P φm φp side u t x|
        = ‖∫ x in (0 : ℝ)..1, phiIntD P φm φp side u t x‖ := by rw [Real.norm_eq_abs]
      _ ≤ (Mf * M1 + MT) * |(1 : ℝ) - 0| := h
      _ = Mf * M1 + MT := by norm_num
  calc |(- deriv (fun s => outer φm φp side (P.x0 s) s) t)
          * (∫ x in (0 : ℝ)..1, phiInt P φm φp side u t x)
        + (u - outer φm φp side (P.x0 t) t)
          * ∫ x in (0 : ℝ)..1, phiIntD P φm φp side u t x|
      ≤ |(- deriv (fun s => outer φm φp side (P.x0 s) s) t)
            * (∫ x in (0 : ℝ)..1, phiInt P φm φp side u t x)|
        + |(u - outer φm φp side (P.x0 t) t)
            * ∫ x in (0 : ℝ)..1, phiIntD P φm φp side u t x| := abs_add_le _ _
    _ ≤ Mf * M0 + (P.stateHi - P.stateLo) * (Mf * M1 + MT) := by
        rw [abs_mul, abs_mul, abs_neg]
        refine add_le_add ?_ ?_
        · exact mul_le_mul (hMf t) hI1 (abs_nonneg _) hMf0
        · exact mul_le_mul hface hI2 (abs_nonneg _) hL0
end Rev128SecondOrderBarrier
