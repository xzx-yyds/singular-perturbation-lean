import SingularPerturbation.SecondOrder.Rev128SecChi

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.JointVariation
open ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
open DiplomPhysical.Pullback.RegularSideSolver
open DiplomPhysical.FiniteInterval
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {Qm Qp : Field}
theorem chart_mem_minus (i : SecondBarrierInputsSimple P φm φp p₀ E) {s t : ℝ}
    (hs : s ∈ spatialInterval) : (coordinate (-1) P.x0 s t, t) ∈ leftClosed P.x0 :=
  coordinate_left_closed P.x0 s t (i.toInputs.h.geometry.interface_inside t).1 hs
theorem chart_mem_plus (i : SecondBarrierInputsSimple P φm φp p₀ E) {s t : ℝ}
    (hs : s ∈ spatialInterval) : (coordinate 1 P.x0 s t, t) ∈ rightClosed P.x0 :=
  coordinate_right_closed P.x0 s t (i.toInputs.h.geometry.interface_inside t).2 hs
theorem u1A_pos_minus (i : SecondBarrierInputsSimple P φm φp p₀ E) {s t : ℝ}
    (hs : s ∈ spatialInterval) : 0 < u1A P φm φp E .minus s t := by
  have hne : P.x0 t - outerEndpoint Side.minus ≠ 0 :=
    x0_sub_endpoint_ne i.toInputs.h.geometry.interface_inside Side.minus t
  have hA := u1A_chart_eq_outerA P φm φp E Side.minus (x := coordinate (-1) P.x0 s t) (t := t) hne
  have hS : u2S P Side.minus (coordinate (-1) P.x0 s t) t = s := u2S_coordinate hne
  rw [hS] at hA
  rw [hA]
  exact mu_A_pos i (chart_mem_minus i hs)
theorem u1A_neg_plus (i : SecondBarrierInputsSimple P φm φp p₀ E) {s t : ℝ}
    (hs : s ∈ spatialInterval) : u1A P φm φp E .plus s t < 0 := by
  have hne : P.x0 t - outerEndpoint Side.plus ≠ 0 :=
    x0_sub_endpoint_ne i.toInputs.h.geometry.interface_inside Side.plus t
  have hA := u1A_chart_eq_outerA P φm φp E Side.plus (x := coordinate 1 P.x0 s t) (t := t) hne
  have hS : u2S P Side.plus (coordinate 1 P.x0 s t) t = s := u2S_coordinate hne
  rw [hS] at hA
  rw [hA]
  exact mu_A_neg i (chart_mem_plus i hs)
theorem exists_u1A_lower (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ s ∈ spatialInterval, ∀ t, a₀ ≤ |u1A P φm φp E side s t| := by
  have hT : 0 < P.T := i.toInputs.h.geometry.period_pos
  have hcont : ContinuousOn (fun q : ℝ × ℝ => u1A P φm φp E side q.1 q.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) P.T) :=
    (frozen_triple_c1 i side).1.continuousOn.mono (fun q hq => ⟨hq.1, trivial⟩)
  have hne : ∀ q ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) P.T),
      u1A P φm φp E side q.1 q.2 ≠ 0 := fun q hq => u1A_ne i side q.1 hq.1 q.2
  obtain ⟨z, hz, hmin⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0:ℝ)) (b := P.T))).exists_isMinOn
    ⟨(0, 0), ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, hT.le⟩⟩⟩ hcont.abs
  have hzpos : 0 < |u1A P φm φp E side z.1 z.2| := abs_pos.mpr (hne z hz)
  refine ⟨|u1A P φm φp E side z.1 z.2|, hzpos, fun s hs t => ?_⟩
  have hper : Function.Periodic (u1A P φm φp E side s) P.T := u1A_periodicT i side s hs
  have hred : u1A P φm φp E side s t = u1A P φm φp E side s (t - ⌊t / P.T⌋ * P.T) := by
    have key := hper.int_mul ⌊t / P.T⌋ (t - ⌊t / P.T⌋ * P.T)
    rw [show t - ⌊t / P.T⌋ * P.T + ⌊t / P.T⌋ * P.T = t from by ring] at key
    exact key
  rw [hred]
  have hmem : (s, t - ⌊t / P.T⌋ * P.T) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) P.T :=
    ⟨hs, rep_mem i t⟩
  exact hmin hmem
theorem exists_u1W_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∃ Cw : ℝ, 0 ≤ Cw ∧ ∀ s ∈ spatialInterval, ∀ t, |u1W P φm φp E side s t| ≤ Cw := by
  have hT : 0 < P.T := i.toInputs.h.geometry.period_pos
  have hcont : ContinuousOn (fun q : ℝ × ℝ => u1W P φm φp E side q.1 q.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) P.T) :=
    (frozen_triple_c1 i side).2.1.continuousOn.mono (fun q hq => ⟨hq.1, trivial⟩)
  obtain ⟨z, hz, hmax⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0:ℝ)) (b := P.T))).exists_isMaxOn
    ⟨(0, 0), ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, hT.le⟩⟩⟩ hcont.abs
  refine ⟨|u1W P φm φp E side z.1 z.2|, abs_nonneg _, fun s hs t => ?_⟩
  have hper : Function.Periodic (u1W P φm φp E side s) P.T := u1W_periodicT i side s hs
  have hred : u1W P φm φp E side s t = u1W P φm φp E side s (t - ⌊t / P.T⌋ * P.T) := by
    have key := hper.int_mul ⌊t / P.T⌋ (t - ⌊t / P.T⌋ * P.T)
    rw [show t - ⌊t / P.T⌋ * P.T + ⌊t / P.T⌋ * P.T = t from by ring] at key
    exact key
  rw [hred]
  have hmem : (s, t - ⌊t / P.T⌋ * P.T) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) P.T :=
    ⟨hs, rep_mem i t⟩
  exact hmax hmem
noncomputable def muSol (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side) : Field :=
  sol (u1A P φm φp E side) (u1W P φm φp E side) (muSource P φm φp E side)
    (outerEndpoint side) P.x0
theorem muSol_spec (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    (∀ t, muSol P φm φp E side 0 t = 0) ∧
    ContinuousOn (Function.uncurry (muSol P φm φp E side)) strip ∧
    (∀ s ∈ spatialInterval, Function.Periodic (muSol P φm φp E side s) P.T) ∧
    (∀ t s, s ∈ spatialInterval → HasDerivWithinAt (fun z => muSol P φm φp E side z t)
      ((P.x0 t - outerEndpoint side)
        * (muSource P φm φp E side s t - u1W P φm φp E side s t * muSol P φm φp E side s t)
        / u1A P φm φp E side s t) spatialInterval s) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ t s, s ∈ spatialInterval → |muSol P φm φp E side s t| ≤ C) := by
  have hper : ∀ s' ∈ spatialInterval,
      Function.Periodic (u1A P φm φp E side s') P.T ∧
        Function.Periodic (u1W P φm φp E side s') P.T ∧
        Function.Periodic (muSource P φm φp E side s') P.T := by
    intro s' hs'
    refine ⟨u1A_periodicT i side s' hs', u1W_periodicT i side s' hs', fun t' => ?_⟩
    show (1 : ℝ) - u1W P φm φp E side s' (t' + P.T) = 1 - u1W P φm φp E side s' t'
    rw [u1W_periodicT i side s' hs' t']
  exact solve_on_strip (a := u1A P φm φp E side) (W := u1W P φm φp E side)
    (h := muSource P φm φp E side) (b := outerEndpoint side) (T := P.T) (x₀ := P.x0)
    i.toInputs.h.geometry.period_pos i.toInputs.hx.continuous
    (fun t => i.toInputs.h.geometry.interface_periodic t)
    (frozen_triple_c1 i side).1.continuousOn (frozen_triple_c1 i side).2.1.continuousOn
    (muSource_contDiffOn_one i side).continuousOn (u1A_ne i side) hper
noncomputable def muChartCoef (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side)
    (t s : ℝ) : ℝ :=
  (P.x0 t - outerEndpoint side) * u1W P φm φp E side s t / u1A P φm φp E side s t
noncomputable def muChartCoefC (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side)
    (t s : ℝ) : ℝ :=
  muChartCoef P φm φp E side t (clamp01 s)
noncomputable def muPhi (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side)
    (t s : ℝ) : ℝ :=
  Real.exp (∫ z in (0 : ℝ)..s, muChartCoefC P φm φp E side t z)
theorem muPhi_pos (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side) (t s : ℝ) :
    0 < muPhi P φm φp E side t s :=
  Real.exp_pos _
theorem muChartCoef_eq_clamped (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side)
    (t : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    muChartCoefC P φm φp E side t s = muChartCoef P φm φp E side t s := by
  show muChartCoef P φm φp E side t (clamp01 s) = muChartCoef P φm φp E side t s
  rw [clamp01_of_mem hs.1 hs.2]
theorem muChartCoef_continuousOn (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    (t : ℝ) :
    ContinuousOn (fun s => muChartCoef P φm φp E side t s) (Icc (0 : ℝ) 1) := by
  have hW := (frozen_triple_c1 i side).2.1.continuousOn
  have hA := (frozen_triple_c1 i side).1.continuousOn
  have hmapW : MapsTo (fun z : ℝ => (z, t)) (Icc (0 : ℝ) 1) strip := fun z hz =>
    ⟨hz, trivial⟩
  have hg : ContinuousOn (fun z : ℝ => (z, t)) (Icc (0 : ℝ) 1) :=
    continuousOn_id.prodMk continuousOn_const
  have hWc : ContinuousOn (fun z : ℝ => u1W P φm φp E side z t) (Icc (0 : ℝ) 1) :=
    hW.comp hg hmapW
  have hAc : ContinuousOn (fun z : ℝ => u1A P φm φp E side z t) (Icc (0 : ℝ) 1) :=
    hA.comp hg hmapW
  exact ((continuousOn_const.mul hWc).div hAc (fun z hz => u1A_ne i side z hz t)).congr
    (fun z _ => rfl)
theorem muChartCoefC_continuous (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    (t : ℝ) : Continuous (fun s => muChartCoefC P φm φp E side t s) := by
  rw [← continuousOn_univ]
  exact (muChartCoef_continuousOn i side t).comp clamp01_continuous.continuousOn
    (fun z _ => clamp01_mem z)
theorem muPhi_continuous (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ) :
    Continuous (fun s => muPhi P φm φp E side t s) := by
  have hfun : (fun s => muPhi P φm φp E side t s)
      = fun s => Real.exp (∫ z in (0 : ℝ)..s, muChartCoefC P φm φp E side t z) := rfl
  rw [hfun]
  exact Real.continuous_exp.comp
    (intervalIntegral.continuous_primitive
      (fun a b => (muChartCoefC_continuous i side t).intervalIntegrable a b) 0)
theorem muPhi_hasDerivAt (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ)
    (s : ℝ) :
    HasDerivAt (fun y => muPhi P φm φp E side t y)
      (muPhi P φm φp E side t s * muChartCoefC P φm φp E side t s) s := by
  have hcontAt : ContinuousAt (fun z => muChartCoefC P φm φp E side t z) s :=
    (muChartCoefC_continuous i side t).continuousAt
  have hint : IntervalIntegrable (fun z => muChartCoefC P φm φp E side t z) volume 0 s :=
    (muChartCoefC_continuous i side t).intervalIntegrable 0 s
  have hmeas : StronglyMeasurableAtFilter (fun z => muChartCoefC P φm φp E side t z)
      (𝓝 s) volume := (muChartCoefC_continuous i side t).stronglyMeasurableAtFilter volume (𝓝 s)
  have hbase : HasDerivAt (fun y => ∫ z in (0 : ℝ)..y, muChartCoefC P φm φp E side t z)
      (muChartCoefC P φm φp E side t s) s :=
    intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt
  have h := hbase.exp
  have hfun : muPhi P φm φp E side t
      = fun y => Real.exp (∫ z in (0 : ℝ)..y, muChartCoefC P φm φp E side t z) := rfl
  rw [hfun]
  exact h
noncomputable def muNu (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side)
    (t s : ℝ) : ℝ :=
  (1 + muSol P φm φp E side s t) * muPhi P φm φp E side t s
theorem muNu_hasDerivAt (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt (fun y => muNu P φm φp E side t y)
      (muPhi P φm φp E side t s * ((P.x0 t - outerEndpoint side) / u1A P φm φp E side s t)) s := by
  have hs : s ∈ spatialInterval := ⟨hs0.le, hs1.le⟩
  have hsol := (muSol_spec i side).2.2.2.1 t s hs
  have hsolAt : HasDerivAt (fun z => muSol P φm φp E side z t)
      ((P.x0 t - outerEndpoint side)
        * (muSource P φm φp E side s t - u1W P φm φp E side s t * muSol P φm φp E side s t)
        / u1A P φm φp E side s t) s :=
    hsol.hasDerivAt (Icc_mem_nhds hs0 hs1)
  have hmu : HasDerivAt (fun z => 1 + muSol P φm φp E side z t)
      ((P.x0 t - outerEndpoint side)
        * (muSource P φm φp E side s t - u1W P φm φp E side s t * muSol P φm φp E side s t)
        / u1A P φm φp E side s t) s :=
    hsolAt.const_add 1
  have hphi := muPhi_hasDerivAt i side t s
  have h := hmu.mul hphi
  have hfun : muNu P φm φp E side t
      = fun y => (1 + muSol P φm φp E side y t) * muPhi P φm φp E side t y := rfl
  rw [hfun]
  have hval : ((P.x0 t - outerEndpoint side)
        * (muSource P φm φp E side s t - u1W P φm φp E side s t * muSol P φm φp E side s t)
        / u1A P φm φp E side s t) * muPhi P φm φp E side t s
      + (1 + muSol P φm φp E side s t)
        * (muPhi P φm φp E side t s * muChartCoefC P φm φp E side t s)
      = muPhi P φm φp E side t s
        * ((P.x0 t - outerEndpoint side) / u1A P φm φp E side s t) := by
    have hne : u1A P φm φp E side s t ≠ 0 := u1A_ne i side s hs t
    have hcl : clamp01 s = s := clamp01_of_mem hs0.le hs1.le
    simp only [muChartCoefC, muChartCoef, muSource, hcl]
    field_simp
    ring
  rw [hval] at h
  exact h
set_option maxHeartbeats 2000000 in
theorem muNu_continuousOn (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ) :
    ContinuousOn (fun s => muNu P φm φp E side t s) (Icc (0 : ℝ) 1) := by
  have hcu := (muSol_spec i side).2.1
  have hg : ContinuousOn (fun z : ℝ => (z, t)) (Icc (0 : ℝ) 1) :=
    continuousOn_id.prodMk continuousOn_const
  have hmap : MapsTo (fun z : ℝ => (z, t)) (Icc (0 : ℝ) 1) strip := fun z hz => ⟨hz, trivial⟩
  have hsol : ContinuousOn (fun s => muSol P φm φp E side s t) (Icc (0 : ℝ) 1) :=
    hcu.comp hg hmap
  have hfun : muNu P φm φp E side t
      = fun s => (1 + muSol P φm φp E side s t) * muPhi P φm φp E side t s := rfl
  rw [hfun]
  exact (continuousOn_const.add hsol).mul (muPhi_continuous i side t).continuousOn
theorem muNu_zero (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ) :
    muNu P φm φp E side t 0 = 1 := by
  have hsol0 := (muSol_spec i side).1 t
  have hphi0 : muPhi P φm φp E side t 0 = 1 := by
    show Real.exp (∫ z in (0 : ℝ)..0, muChartCoefC P φm φp E side t z) = 1
    rw [intervalIntegral.integral_same, Real.exp_zero]
  show (1 + muSol P φm φp E side 0 t) * muPhi P φm φp E side t 0 = 1
  rw [hsol0, hphi0]
  ring
theorem muNu_mono (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ) :
    ∀ s ∈ Icc (0 : ℝ) 1, 1 ≤ muNu P φm φp E side t s := by
  have hmono : StrictMonoOn (fun s => muNu P φm φp E side t s) (Icc (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1) (muNu_continuousOn i side t) ?_
    intro s hs
    rw [interior_Icc] at hs
    have h := muNu_hasDerivAt i side t hs.1 hs.2
    rw [h.deriv]
    have hphi := muPhi_pos P φm φp E side t s
    have hk : (P.x0 t - outerEndpoint side) / u1A P φm φp E side s t > 0 := by
      cases side
      · exact div_pos (by
          simp only [outerEndpoint]; linarith [(i.toInputs.h.geometry.interface_inside t).1])
          (u1A_pos_minus i ⟨hs.1.le, hs.2.le⟩)
      · exact div_pos_of_neg_of_neg (by
          simp only [outerEndpoint]; linarith [(i.toInputs.h.geometry.interface_inside t).2])
          (u1A_neg_plus i ⟨hs.1.le, hs.2.le⟩)
    exact mul_pos hphi hk
  intro s hs
  calc (1 : ℝ) = muNu P φm φp E side t 0 := (muNu_zero i side t).symm
    _ ≤ muNu P φm φp E side t s :=
        hmono.monotoneOn ⟨le_rfl, by norm_num⟩ hs hs.1
theorem mu_pos (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {x t : ℝ}
    (hx : (x, t) ∈ sideDomain P side) : 0 < muSide P φm φp E side x t := by
  have hne : P.x0 t - outerEndpoint side ≠ 0 :=
    x0_sub_endpoint_ne i.toInputs.h.geometry.interface_inside side t
  set s : ℝ := (x - outerEndpoint side) / (P.x0 t - outerEndpoint side) with hsdef
  have hs : s ∈ spatialInterval := chart_of_sideDomain i.toInputs.h.geometry.interface_inside hx
  have hcoord : coordinate (outerEndpoint side) P.x0 s t = x := coordinate_u2S hne
  have hmu : muSide P φm φp E side x t = 1 + muSol P φm φp E side s t := by
    have hphy : muSide P φm φp E side x t
        = physical (u1A P φm φp E side) (u1W P φm φp E side) (muSource P φm φp E side)
            (outerEndpoint side) P.x0 x t + 1 := rfl
    rw [hphy]
    show sol (u1A P φm φp E side) (u1W P φm φp E side) (muSource P φm φp E side)
        (outerEndpoint side) P.x0 ((x - outerEndpoint side) / (P.x0 t - outerEndpoint side)) t + 1
      = 1 + sol (u1A P φm φp E side) (u1W P φm φp E side) (muSource P φm φp E side)
          (outerEndpoint side) P.x0 s t
    rw [← hsdef]
    ring
  have hmono := muNu_mono i side t s hs
  have hphi := muPhi_pos P φm φp E side t s
  have hnu : muNu P φm φp E side t s = muSide P φm φp E side x t * muPhi P φm φp E side t s := by
    show (1 + muSol P φm φp E side s t) * muPhi P φm φp E side t s = _
    rw [hmu]
  have h1 : 1 ≤ muSide P φm φp E side x t * muPhi P φm φp E side t s := by
    rw [← hnu]; exact hmono
  have h2 : 1 / muPhi P φm φp E side t s ≤ muSide P φm φp E side x t := by
    rw [div_le_iff₀ hphi]
    linarith
  have h3 : 0 < 1 / muPhi P φm φp E side t s := by positivity
  linarith
theorem exists_mu_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x t, (x, t) ∈ sideDomain P side →
      |muSide P φm φp E side x t| ≤ M := by
  obtain ⟨C, hC, hCb⟩ := (muSol_spec i side).2.2.2.2
  refine ⟨1 + C, by linarith, fun x t hx => ?_⟩
  have hne : P.x0 t - outerEndpoint side ≠ 0 :=
    x0_sub_endpoint_ne i.toInputs.h.geometry.interface_inside side t
  have hs : (x - outerEndpoint side) / (P.x0 t - outerEndpoint side) ∈ spatialInterval :=
    chart_of_sideDomain i.toInputs.h.geometry.interface_inside hx
  have hmu : muSide P φm φp E side x t
      = 1 + muSol P φm φp E side ((x - outerEndpoint side) / (P.x0 t - outerEndpoint side)) t := by
    have hphy : muSide P φm φp E side x t
        = physical (u1A P φm φp E side) (u1W P φm φp E side) (muSource P φm φp E side)
            (outerEndpoint side) P.x0 x t + 1 := rfl
    rw [hphy]
    show physical (u1A P φm φp E side) (u1W P φm φp E side) (muSource P φm φp E side)
        (outerEndpoint side) P.x0 x t + 1
      = 1 + sol (u1A P φm φp E side) (u1W P φm φp E side) (muSource P φm φp E side)
          (outerEndpoint side) P.x0 ((x - outerEndpoint side) / (P.x0 t - outerEndpoint side)) t
    simp only [physical]
    ring
  rw [hmu, abs_le]
  have := hCb t _ hs
  constructor <;> linarith [neg_abs_le (muSol P φm φp E side ((x - outerEndpoint side) / (P.x0 t - outerEndpoint side)) t), le_abs_self (muSol P φm φp E side ((x - outerEndpoint side) / (P.x0 t - outerEndpoint side)) t)]
theorem muChartCoef_abs_le {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {a₀ Cw : ℝ} (ha₀ : 0 < a₀)
    (hCw : 0 ≤ Cw)
    (hA : ∀ s ∈ spatialInterval, ∀ t, a₀ ≤ |u1A P φm φp E side s t|)
    (hW : ∀ s ∈ spatialInterval, ∀ t, |u1W P φm φp E side s t| ≤ Cw) (t : ℝ) {s : ℝ}
    (hs : s ∈ spatialInterval) :
    |muChartCoef P φm φp E side t s| ≤ 2 * Cw / a₀ := by
  have hk : |P.x0 t - outerEndpoint side| ≤ 2 := by
    have hlo := (i.toInputs.h.geometry.interface_inside t).1
    have hhi := (i.toInputs.h.geometry.interface_inside t).2
    cases side
    · simp only [outerEndpoint]
      rw [abs_le]
      constructor <;> linarith
    · simp only [outerEndpoint]
      rw [abs_le]
      constructor <;> linarith
  have hne : u1A P φm φp E side s t ≠ 0 := u1A_ne i side s hs t
  have habs : 0 < |u1A P φm φp E side s t| := abs_pos.mpr hne
  have hle : a₀ ≤ |u1A P φm φp E side s t| := hA s hs t
  have hWb : |u1W P φm φp E side s t| ≤ Cw := hW s hs t
  have hnum : |P.x0 t - outerEndpoint side| * |u1W P φm φp E side s t| ≤ 2 * Cw := by
    nlinarith [hk, hWb, hCw, abs_nonneg (P.x0 t - outerEndpoint side),
      abs_nonneg (u1W P φm φp E side s t)]
  show |(P.x0 t - outerEndpoint side) * u1W P φm φp E side s t / u1A P φm φp E side s t|
      ≤ 2 * Cw / a₀
  rw [abs_div, abs_mul]
  refine (div_le_iff₀ habs).mpr ?_
  rw [show 2 * Cw / a₀ * |u1A P φm φp E side s t| = 2 * Cw * |u1A P φm φp E side s t| / a₀ from by
    field_simp]
  refine (le_div_iff₀ ha₀).mpr ?_
  nlinarith [hnum, hle, hCw, habs.le, ha₀.le]
theorem muPhi_ge {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {a₀ Cw : ℝ} (ha₀ : 0 < a₀)
    (hCw : 0 ≤ Cw)
    (hA : ∀ s ∈ spatialInterval, ∀ t, a₀ ≤ |u1A P φm φp E side s t|)
    (hW : ∀ s ∈ spatialInterval, ∀ t, |u1W P φm φp E side s t| ≤ Cw) (t : ℝ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    Real.exp (-(2 * Cw / a₀)) ≤ muPhi P φm φp E side t s := by
  have hM : 0 ≤ 2 * Cw / a₀ := by positivity
  have hcoef : ∀ z ∈ Ι (0 : ℝ) s, ‖muChartCoefC P φm φp E side t z‖ ≤ 2 * Cw / a₀ := by
    intro z _
    have hcl : clamp01 z ∈ spatialInterval := clamp01_mem z
    show |muChartCoef P φm φp E side t (clamp01 z)| ≤ 2 * Cw / a₀
    exact muChartCoef_abs_le i side ha₀ hCw hA hW t hcl
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const hcoef
  rw [Real.norm_eq_abs, sub_zero] at hbound
  have hs1 : |s| ≤ 1 := by rw [abs_of_nonneg hs.1]; exact hs.2
  have h3 : |∫ z in (0 : ℝ)..s, muChartCoefC P φm φp E side t z| ≤ 2 * Cw / a₀ := by
    calc |∫ z in (0 : ℝ)..s, muChartCoefC P φm φp E side t z|
        ≤ 2 * Cw / a₀ * |s| := hbound
      _ ≤ 2 * Cw / a₀ * 1 := by
          exact mul_le_mul_of_nonneg_left hs1 hM
      _ = 2 * Cw / a₀ := by ring
  have h4 : -(2 * Cw / a₀) ≤ ∫ z in (0 : ℝ)..s, muChartCoefC P φm φp E side t z := by
    have := neg_abs_le (∫ z in (0 : ℝ)..s, muChartCoefC P φm φp E side t z)
    linarith [h3]
  calc Real.exp (-(2 * Cw / a₀))
      ≤ Real.exp (∫ z in (0 : ℝ)..s, muChartCoefC P φm φp E side t z) := Real.exp_le_exp.mpr h4
    _ = muPhi P φm φp E side t s := rfl
theorem muPhi_le {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {a₀ Cw : ℝ} (ha₀ : 0 < a₀)
    (hCw : 0 ≤ Cw)
    (hA : ∀ s ∈ spatialInterval, ∀ t, a₀ ≤ |u1A P φm φp E side s t|)
    (hW : ∀ s ∈ spatialInterval, ∀ t, |u1W P φm φp E side s t| ≤ Cw) (t : ℝ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    muPhi P φm φp E side t s ≤ Real.exp (2 * Cw / a₀) := by
  have hM : 0 ≤ 2 * Cw / a₀ := by positivity
  have hcoef : ∀ z ∈ Ι (0 : ℝ) s, ‖muChartCoefC P φm φp E side t z‖ ≤ 2 * Cw / a₀ := by
    intro z _
    have hcl : clamp01 z ∈ spatialInterval := clamp01_mem z
    show |muChartCoef P φm φp E side t (clamp01 z)| ≤ 2 * Cw / a₀
    exact muChartCoef_abs_le i side ha₀ hCw hA hW t hcl
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const hcoef
  rw [Real.norm_eq_abs, sub_zero] at hbound
  have hs1 : |s| ≤ 1 := by rw [abs_of_nonneg hs.1]; exact hs.2
  have h3 : |∫ z in (0 : ℝ)..s, muChartCoefC P φm φp E side t z| ≤ 2 * Cw / a₀ := by
    calc |∫ z in (0 : ℝ)..s, muChartCoefC P φm φp E side t z|
        ≤ 2 * Cw / a₀ * |s| := hbound
      _ ≤ 2 * Cw / a₀ * 1 := mul_le_mul_of_nonneg_left hs1 hM
      _ = 2 * Cw / a₀ := by ring
  have h5 : ∫ z in (0 : ℝ)..s, muChartCoefC P φm φp E side t z ≤ 2 * Cw / a₀ := by
    have := le_abs_self (∫ z in (0 : ℝ)..s, muChartCoefC P φm φp E side t z)
    linarith [h3]
  calc muPhi P φm φp E side t s
      = Real.exp (∫ z in (0 : ℝ)..s, muChartCoefC P φm φp E side t z) := rfl
    _ ≤ Real.exp (2 * Cw / a₀) := Real.exp_le_exp.mpr h5
theorem exists_mu_lower_side {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∃ c : ℝ, 0 < c ∧ ∀ x t, (x, t) ∈ sideDomain P side →
      c ≤ muSide P φm φp E side x t := by
  obtain ⟨a₀, ha₀, hA⟩ := exists_u1A_lower i side
  obtain ⟨Cw, hCw, hW⟩ := exists_u1W_bound i side
  refine ⟨Real.exp (-(2 * Cw / a₀)), Real.exp_pos _, fun x t hx => ?_⟩
  have hne : P.x0 t - outerEndpoint side ≠ 0 :=
    x0_sub_endpoint_ne i.toInputs.h.geometry.interface_inside side t
  set s : ℝ := (x - outerEndpoint side) / (P.x0 t - outerEndpoint side) with hsdef
  have hs : s ∈ spatialInterval := chart_of_sideDomain i.toInputs.h.geometry.interface_inside hx
  have hmu : muSide P φm φp E side x t = 1 + muSol P φm φp E side s t := by
    have hphy : muSide P φm φp E side x t
        = physical (u1A P φm φp E side) (u1W P φm φp E side) (muSource P φm φp E side)
            (outerEndpoint side) P.x0 x t + 1 := rfl
    rw [hphy]
    show physical (u1A P φm φp E side) (u1W P φm φp E side) (muSource P φm φp E side)
        (outerEndpoint side) P.x0 x t + 1
      = 1 + sol (u1A P φm φp E side) (u1W P φm φp E side) (muSource P φm φp E side)
          (outerEndpoint side) P.x0 s t
    simp only [physical]
    ring
  have hmono := muNu_mono i side t s hs
  have hphi := muPhi_pos P φm φp E side t s
  have hge := muPhi_ge i side ha₀ hCw hA hW t hs
  have hnu : muNu P φm φp E side t s = muSide P φm φp E side x t * muPhi P φm φp E side t s := by
    show (1 + muSol P φm φp E side s t) * muPhi P φm φp E side t s = _
    rw [hmu]
  have h1 : 1 ≤ muSide P φm φp E side x t * muPhi P φm φp E side t s := by
    rw [← hnu]; exact hmono
  have h2 : 1 / muPhi P φm φp E side t s ≤ muSide P φm φp E side x t := by
    rw [div_le_iff₀ hphi]
    linarith
  have hΦle := muPhi_le i side ha₀ hCw hA hW t ⟨hs.1, hs.2⟩
  have h3 : Real.exp (-(2 * Cw / a₀)) ≤ 1 / muPhi P φm φp E side t s := by
    calc Real.exp (-(2 * Cw / a₀)) = Real.exp (-(2 * Cw / a₀)) := rfl
      _ = 1 / Real.exp (2 * Cw / a₀) := by
          rw [one_div, ← Real.exp_neg]
      _ ≤ 1 / muPhi P φm φp E side t s :=
          one_div_le_one_div_of_le hphi hΦle
  linarith
theorem exists_mu_lower {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∃ c : ℝ, 0 < c ∧ ∀ side x t, (x, t) ∈ sideDomain P side →
      c ≤ muSide P φm φp E side x t := by
  obtain ⟨c₁, hc₁, h₁⟩ := exists_mu_lower_side i .minus
  obtain ⟨c₂, hc₂, h₂⟩ := exists_mu_lower_side i .plus
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun side x t hx => ?_⟩
  cases side
  · exact le_trans (min_le_left _ _) (h₁ x t hx)
  · exact le_trans (min_le_right _ _) (h₂ x t hx)
end Rev128SecondOrderBarrier
