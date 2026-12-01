import SingularPerturbation.SecondOrder.Rev128SecQ1BarLimit

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
open Set Filter MeasureTheory
open scoped Topology ContDiff
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularSideSolver DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.SideJets ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def phi3Trace (P : EquationData) (φm φp : Field) (side : Side) : ℝ → ℝ :=
  fun t => derivWithin (fun x => sideDx2 P side (outer φm φp side) t x)
    (sideInterval P side t) (P.x0 t)
noncomputable def v1xxTrace (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side) : ℝ → ℝ :=
  fun t => sideDx2 P side (regular1 P φm φp E side) t (P.x0 t)
noncomputable def v2xTrace (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side) : ℝ → ℝ :=
  fun t => sideDx P side (outer2Frozen P φm φp E side) t (P.x0 t)
noncomputable def muxTrace (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side) : ℝ → ℝ :=
  fun t => sideDx P side (muSide P φm φp E side) t (P.x0 t)
noncomputable def p1DerivTrace (P : EquationData) (φm φp Qm Qp : Field) (E : ℝ) : ℝ → ℝ :=
  fun t => deriv (p1 P φm φp Qm Qp E) t
private theorem sideMem_of_sideInterval {side : Side} {t : ℝ} (x : ℝ)
    (hx : x ∈ sideInterval P side t) : (x, t) ∈ sideDomain P side := by
  cases side <;> exact hx
private theorem mem_sideDomain_x0 (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (side : Side) (t : ℝ) : (P.x0 t, t) ∈ sideDomain P side :=
  sideMem_of_sideInterval (P := P) (P.x0 t)
    (x0_mem_sideInterval (i.toInputs.h.geometry.interface_inside t))
private theorem sideDx_eq_direction_of_contDiffOn {G : Field} {side : Side} {x t : ℝ}
    (hgeo : ∀ τ, P.x0 τ ∈ Ioo (-1 : ℝ) 1)
    (hG : ContDiffOn ℝ 1 (Function.uncurry G) (sideDomain P side))
    (hx : x ∈ sideInterval P side t) :
    derivWithin (fun y => G y t) (sideInterval P side t) x =
      direction (sideDomain P side) (Function.uncurry G) (1, 0) (x, t) := by
  have hmem : (x, t) ∈ sideDomain P side := sideMem_of_sideInterval (P := P) x hx
  have hF : HasFDerivWithinAt (Function.uncurry G)
      (fderivWithin ℝ (Function.uncurry G) (sideDomain P side) (x, t))
      (sideDomain P side) (x, t) :=
    ((hG.differentiableOn (by norm_num)) _ hmem).hasFDerivWithinAt
  have hc : HasDerivWithinAt (fun y : ℝ => (y, t)) ((1 : ℝ), (0 : ℝ))
      (sideInterval P side t) x :=
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x t)).hasDerivWithinAt
  have hmap : MapsTo (fun y : ℝ => (y, t)) (sideInterval P side t) (sideDomain P side) :=
    fun y hy => sideMem_of_sideInterval (P := P) y hy
  have hcomp := hF.comp_hasDerivWithinAt x hc hmap
  simpa only [Function.comp_def, Function.uncurry_apply_pair, direction] using
    hcomp.derivWithin (sideInterval_uniqueDiff hgeo side t x hx)
private theorem eqOn_Icc_of_eqOn_Ioo {f g : ℝ → ℝ} {α β : ℝ} (hαβ : α < β)
    (hf : ContinuousOn f (Icc α β)) (hg : ContinuousOn g (Icc α β))
    (hfg : EqOn f g (Ioo α β)) : EqOn f g (Icc α β) := by
  intro x hx
  have hcl : x ∈ closure (Ioo α β) := by
    rwa [closure_Ioo hαβ.ne]
  haveI : (𝓝[Ioo α β] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have ht1 : Tendsto f (𝓝[Ioo α β] x) (𝓝 (f x)) :=
    (hf.continuousWithinAt hx).mono_left (nhdsWithin_mono x Ioo_subset_Icc_self)
  have ht2 : Tendsto g (𝓝[Ioo α β] x) (𝓝 (g x)) :=
    (hg.continuousWithinAt hx).mono_left (nhdsWithin_mono x Ioo_subset_Icc_self)
  have hev : f =ᶠ[𝓝[Ioo α β] x] g := eventually_nhdsWithin_of_forall (fun _ hy => hfg hy)
  exact tendsto_nhds_unique ht1 (ht2.congr' hev.symm)
theorem sideDx2_outer_eq_spaceFx (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (side : Side) (t : ℝ) :
    EqOn (sideDx2 P side (outer φm φp side) t)
      (fun x => spaceFx (sideDomain P side) (sideA P side) (sideF P side) (outer φm φp side) x t)
      (sideInterval P side t) := by
  have hgeo := i.toInputs.h.geometry
  have hc : Continuous P.x0 := hgeo.interface_continuous
  have hu := uniqueDiff_sideDomain i side
  have hg3 := outer_contDiffOn_three i side
  have hg2 : ContDiffOn ℝ 2 (Function.uncurry (outer φm φp side)) (sideDomain P side) :=
    hg3.of_le (by norm_num)
  have hS1 : ContDiffOn ℝ 1 (sideDx P side (outer φm φp side) t) (sideInterval P side t) :=
    sideDx_contDiffOn hgeo.interface_inside hg3 (by norm_num)
  have hcontL : ContinuousOn (sideDx2 P side (outer φm φp side) t) (sideInterval P side t) :=
    sideDx2_continuousOn_outer i
  have hcontR : ContinuousOn (fun x => spaceFx (sideDomain P side) (sideA P side) (sideF P side)
      (outer φm φp side) x t) (sideInterval P side t) := by
    have hsp := (spaceFx_contDiffOn_two i side).continuousOn
    have hcl : ContinuousOn (fun x => Function.uncurry (spaceFx (sideDomain P side) (sideA P side)
        (sideF P side) (outer φm φp side)) (x, t)) (sideInterval P side t) :=
      hsp.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x hx => sideMem_of_sideInterval (P := P) x hx)
    simpa only [Function.uncurry_apply_pair] using hcl
  have hIoo : ∀ α β : ℝ, α < β → sideInterval P side t = Icc α β →
      (∀ x ∈ Ioo α β, (x, t) ∈ sideOpen P side) →
      EqOn (sideDx2 P side (outer φm φp side) t)
        (fun x => spaceFx (sideDomain P side) (sideA P side) (sideF P side)
          (outer φm φp side) x t) (sideInterval P side t) := by
    intro α β hαβ hset hmem
    rw [hset]
    refine eqOn_Icc_of_eqOn_Ioo hαβ (by rwa [← hset]) (by rwa [← hset]) ?_
    intro x hx
    have hxop : (x, t) ∈ sideOpen P side := hmem x hx
    have hD : sideDomain P side ∈ 𝓝 (x, t) := by
      cases side with
      | minus => exact left_nhds hc hxop
      | plus => exact right_nhds hc hxop
    have hI : sideInterval P side t ∈ 𝓝 x := by
      rw [hset]
      exact Icc_mem_nhds hx.1 hx.2
    have hlit : HasDerivAt (fun y => dx (outer φm φp side) y t)
        (direction (sideDomain P side)
          (direction (sideDomain P side) (Function.uncurry (outer φm φp side)) (1, 0)) (1, 0)
          (x, t)) x :=
      interior_second hD hu hg2
    have hdx_eq : sideDx P side (outer φm φp side) t =ᶠ[𝓝 x]
        fun y => dx (outer φm φp side) y t := by
      have hsub : ∀ᶠ y in 𝓝 x, y ∈ Ioo α β := isOpen_Ioo.mem_nhds hx
      filter_upwards [hsub] with y hy
      have hyI : sideInterval P side t ∈ 𝓝 y := by
        rw [hset]
        exact Icc_mem_nhds hy.1 hy.2
      simp only [sideDx, dx]
      exact derivWithin_of_mem_nhds hyI
    have hsd : HasDerivAt (sideDx P side (outer φm φp side) t)
        (sideDx2 P side (outer φm φp side) t x) x :=
      (sideDx_hasDerivWithinAt hS1 (by rw [hset]; exact Ioo_subset_Icc_self hx)).hasDerivAt hI
    have h1 : sideDx2 P side (outer φm φp side) t x =
        direction (sideDomain P side)
          (direction (sideDomain P side) (Function.uncurry (outer φm φp side)) (1, 0)) (1, 0)
          (x, t) :=
      hsd.unique (hlit.congr_of_eventuallyEq hdx_eq)
    rw [h1, ← spaceFx_eq_second i side hxop]
  cases side with
  | minus => exact hIoo (-1) (P.x0 t) (hgeo.interface_inside t).1 rfl (fun _ hx => hx)
  | plus => exact hIoo (P.x0 t) 1 (hgeo.interface_inside t).2 rfl (fun _ hx => hx)
theorem phi3Trace_contDiff (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiff ℝ 1 (phi3Trace P φm φp side) := by
  have hgeo := i.toInputs.h.geometry
  have hdir : ContDiffOn ℝ 1
      (direction (sideDomain P side) (Function.uncurry (spaceFx (sideDomain P side)
        (sideA P side) (sideF P side) (outer φm φp side))) (1, 0))
      (sideDomain P side) :=
    direction_smooth (uniqueDiff_sideDomain i side) (spaceFx_contDiffOn_two i side) (1, 0)
  have hc : ContDiff ℝ 1 (fun t : ℝ => (P.x0 t, t)) :=
    (i.toInputs.hx.of_le (by norm_num)).prodMk contDiff_id
  have hcomp : ContDiff ℝ 1 (fun t : ℝ =>
      direction (sideDomain P side) (Function.uncurry (spaceFx (sideDomain P side)
        (sideA P side) (sideF P side) (outer φm φp side))) (1, 0) (P.x0 t, t)) :=
    hdir.comp_contDiff hc (mem_sideDomain_x0 i side)
  have hfun : phi3Trace P φm φp side = fun t : ℝ =>
      direction (sideDomain P side) (Function.uncurry (spaceFx (sideDomain P side)
        (sideA P side) (sideF P side) (outer φm φp side))) (1, 0) (P.x0 t, t) := by
    funext t
    have heq := sideDx2_outer_eq_spaceFx i side t
    have hx0 : P.x0 t ∈ sideInterval P side t := x0_mem_sideInterval (hgeo.interface_inside t)
    calc
      phi3Trace P φm φp side t
        = derivWithin (sideDx2 P side (outer φm φp side) t) (sideInterval P side t) (P.x0 t) := rfl
      _ = derivWithin (fun y => spaceFx (sideDomain P side) (sideA P side) (sideF P side)
            (outer φm φp side) y t) (sideInterval P side t) (P.x0 t) :=
          derivWithin_congr heq (heq hx0)
      _ = direction (sideDomain P side) (Function.uncurry (spaceFx (sideDomain P side)
            (sideA P side) (sideF P side) (outer φm φp side))) (1, 0) (P.x0 t, t) :=
          sideDx_eq_direction_of_contDiffOn hgeo.interface_inside
            ((spaceFx_contDiffOn_two i side).of_le (by norm_num)) hx0
  rw [hfun]
  exact hcomp
theorem phi3Trace_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    Function.Periodic (phi3Trace P φm φp side) P.T := by
  intro t
  have hgeo := i.toInputs.h.geometry
  have hper := outer_periodicT i side
  have hx0 : P.x0 (t + P.T) = P.x0 t := hgeo.interface_periodic t
  have hI : sideInterval P side (t + P.T) = sideInterval P side t := by
    cases side <;> simp only [sideInterval, hx0]
  have hdx : EqOn (sideDx P side (outer φm φp side) (t + P.T))
      (sideDx P side (outer φm φp side) t) (sideInterval P side t) := by
    intro y hy
    simp only [sideDx, hI]
    exact derivWithin_congr (fun z hz => hper _ (sideMem_of_sideInterval (P := P) z hz))
      (hper _ (sideMem_of_sideInterval (P := P) y hy))
  have hdx2 : EqOn (sideDx2 P side (outer φm φp side) (t + P.T))
      (sideDx2 P side (outer φm φp side) t) (sideInterval P side t) := by
    intro y hy
    simp only [sideDx2, hI]
    exact derivWithin_congr hdx (hdx hy)
  simp only [phi3Trace, hI, hx0]
  exact derivWithin_congr hdx2 (hdx2 (x0_mem_sideInterval (hgeo.interface_inside t)))
private theorem chartSlope_hasDerivAt_chartSlope2_regular1 {side : Side} {t x : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (hx : (x, t) ∈ sideOpen P side) :
    HasDerivAt (chartSlope (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
        (outerEndpoint side) P.x0 t)
      (chartSlope2 (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
        (u1AS P φm φp E side) (u1WS P φm φp E side) (u1HS P φm φp E side)
        (outerEndpoint side) P.x0 t x) x := by
  obtain ⟨hA1, hW1, hH1⟩ := frozen_triple_c1 i side
  have hn : ∀ s ∈ spatialInterval, ∀ τ, u1A P φm φp E side s τ ≠ 0 := u1A_ne i side
  obtain ⟨hs1, hs2⟩ := chart_of_sideOpen i.toInputs.h.geometry.interface_inside hx
  have hs : (x - outerEndpoint side) / (P.x0 t - outerEndpoint side) ∈ spatialInterval :=
    ⟨hs1.le, hs2.le⟩
  exact chartSlope_hasDerivAt_chartSlope2 (a := u1A P φm φp E side) (W := u1W P φm φp E side)
    (h := u1H P φm φp E side) (b := outerEndpoint side) (x₀ := P.x0) (t := t) (x := x)
    (x0_sub_endpoint_ne i.toInputs.h.geometry.interface_inside side t)
    ⟨hs1, hs2⟩ (hn _ hs t)
    (chart_sDeriv_of_contDiffOn_one hA1 _ hs t)
    (chart_sDeriv_of_contDiffOn_one hW1 _ hs t)
    (chart_sDeriv_of_contDiffOn_one hH1 _ hs t)
    (sol_sDeriv_within hA1 hW1 hH1 hn _ hs t)
theorem sideDx2_eq_chartSlope2_regular1 {side : Side} {t : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    EqOn (sideDx2 P side (regular1 P φm φp E side) t)
      (chartSlope2 (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
        (u1AS P φm φp E side) (u1WS P φm φp E side) (u1HS P φm φp E side)
        (outerEndpoint side) P.x0 t) (sideInterval P side t) := by
  have hgeo := i.toInputs.h.geometry
  obtain ⟨hA1, hW1, hH1⟩ := frozen_triple_c1 i side
  have hn : ∀ s ∈ spatialInterval, ∀ τ, u1A P φm φp E side s τ ≠ 0 := u1A_ne i side
  have hg : ContinuousOn (chartSlope (u1A P φm φp E side) (u1W P φm φp E side)
      (u1H P φm φp E side) (outerEndpoint side) P.x0 t) (sideInterval P side t) :=
    (chartSlope_contDiffOn_of_chart (P := P) (side := side) (t := t) (n := 1) (by norm_num) i
      (rhsOf_contDiffOn_one (u1A_contDiffOn_two i side) (u1W_contDiffOn_two i side)
        (u1H_contDiffOn_two i side) hn (i.toInputs.hx.of_le (by norm_num)))).continuousOn
  have hH : ContinuousOn (chartSlope2 (u1A P φm φp E side) (u1W P φm φp E side)
      (u1H P φm φp E side) (u1AS P φm φp E side) (u1WS P φm φp E side)
      (u1HS P φm φp E side) (outerEndpoint side) P.x0 t) (sideInterval P side t) :=
    (chartSlope2_contDiffOn_of_chart (P := P) (side := side) (t := t) (n := 1) (by norm_num) i
      (u1_rhsSlope_contDiffOn_one i side)).continuousOn
  cases side with
  | minus =>
    have hlt : (-1 : ℝ) < P.x0 t := (hgeo.interface_inside t).1
    have hf : ContinuousOn (fun y => regular1 P φm φp E .minus y t) (Icc (-1) (P.x0 t)) :=
      (slice_contDiffOn (P := P) (side := .minus) (t := t)
        (regular1_contDiffOn_one_closed (side := .minus) i)).continuousOn
    refine derivWithin_Icc_eq_field_two (f := fun y => regular1 P φm φp E .minus y t)
      (g := chartSlope (u1A P φm φp E .minus) (u1W P φm φp E .minus) (u1H P φm φp E .minus)
        (-1) P.x0 t)
      (h := chartSlope2 (u1A P φm φp E .minus) (u1W P φm φp E .minus) (u1H P φm φp E .minus)
        (u1AS P φm φp E .minus) (u1WS P φm φp E .minus) (u1HS P φm φp E .minus)
        (-1) P.x0 t) hlt hf ?_ hg ?_ hH
    · intro x hx
      have heq := sideDx_eq_chartSlope_regular1 (P := P) (side := .minus) (t := t) i
        (Ioo_subset_Icc_self hx)
      have hd := ((slice_contDiffOn (P := P) (side := .minus) (t := t)
        (regular1_contDiffOn_one_closed (side := .minus) i)).differentiableOn (by norm_num)
        x (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
      have hd' : HasDerivAt (fun y => regular1 P φm φp E .minus y t)
          (sideDx P .minus (regular1 P φm φp E .minus) t x) x := by
        rwa [← hd.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hlt) x (Ioo_subset_Icc_self hx))] at hd
      rw [heq] at hd'
      exact hd'
    · intro x hx
      exact chartSlope_hasDerivAt_chartSlope2_regular1 i (show (x, t) ∈ sideOpen P .minus from hx)
  | plus =>
    have hlt : P.x0 t < (1 : ℝ) := (hgeo.interface_inside t).2
    have hf : ContinuousOn (fun y => regular1 P φm φp E .plus y t) (Icc (P.x0 t) 1) :=
      (slice_contDiffOn (P := P) (side := .plus) (t := t)
        (regular1_contDiffOn_one_closed (side := .plus) i)).continuousOn
    refine derivWithin_Icc_eq_field_two (f := fun y => regular1 P φm φp E .plus y t)
      (g := chartSlope (u1A P φm φp E .plus) (u1W P φm φp E .plus) (u1H P φm φp E .plus)
        1 P.x0 t)
      (h := chartSlope2 (u1A P φm φp E .plus) (u1W P φm φp E .plus) (u1H P φm φp E .plus)
        (u1AS P φm φp E .plus) (u1WS P φm φp E .plus) (u1HS P φm φp E .plus)
        1 P.x0 t) hlt hf ?_ hg ?_ hH
    · intro x hx
      have heq := sideDx_eq_chartSlope_regular1 (P := P) (side := .plus) (t := t) i
        (Ioo_subset_Icc_self hx)
      have hd := ((slice_contDiffOn (P := P) (side := .plus) (t := t)
        (regular1_contDiffOn_one_closed (side := .plus) i)).differentiableOn (by norm_num)
        x (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
      have hd' : HasDerivAt (fun y => regular1 P φm φp E .plus y t)
          (sideDx P .plus (regular1 P φm φp E .plus) t x) x := by
        rwa [← hd.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hlt) x (Ioo_subset_Icc_self hx))] at hd
      rw [heq] at hd'
      exact hd'
    · intro x hx
      exact chartSlope_hasDerivAt_chartSlope2_regular1 i (show (x, t) ∈ sideOpen P .plus from hx)
theorem v1xxTrace_eq_rhsSlope (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (side : Side) (t : ℝ) :
    v1xxTrace P φm φp E side t =
      rhsSlope (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
        (outerEndpoint side) P.x0 (u1AS P φm φp E side) (u1WS P φm φp E side)
        (u1HS P φm φp E side) 1 t / (P.x0 t - outerEndpoint side) := by
  have hx0 : P.x0 t ∈ sideInterval P side t :=
    x0_mem_sideInterval (i.toInputs.h.geometry.interface_inside t)
  have h := sideDx2_eq_chartSlope2_regular1 (P := P) (side := side) (t := t) i hx0
  have hne : P.x0 t - outerEndpoint side ≠ 0 :=
    x0_sub_endpoint_ne i.toInputs.h.geometry.interface_inside side t
  simpa only [v1xxTrace, chartSlope2, div_self hne] using h
theorem v1xxTrace_contDiff (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiff ℝ 1 (v1xxTrace P φm φp E side) := by
  have hR := u1_rhsSlope_contDiffOn_one i side
  have hc : ContDiff ℝ 1 (fun t : ℝ => ((1 : ℝ), t)) := by fun_prop
  have hm : ∀ t : ℝ, ((1 : ℝ), t) ∈ strip := fun t => ⟨by norm_num [spatialInterval], mem_univ t⟩
  have hnum : ContDiff ℝ 1 (fun t : ℝ => rhsSlope (u1A P φm φp E side) (u1W P φm φp E side)
      (u1H P φm φp E side) (outerEndpoint side) P.x0 (u1AS P φm φp E side)
      (u1WS P φm φp E side) (u1HS P φm φp E side) 1 t) :=
    hR.comp_contDiff hc hm
  have hden : ContDiff ℝ 1 (fun t : ℝ => P.x0 t - outerEndpoint side) :=
    (i.toInputs.hx.of_le (by norm_num)).sub contDiff_const
  have hdiv := hnum.div hden (x0_sub_endpoint_ne i.toInputs.h.geometry.interface_inside side)
  have hfun : v1xxTrace P φm φp E side = (fun t : ℝ => rhsSlope (u1A P φm φp E side)
      (u1W P φm φp E side) (u1H P φm φp E side) (outerEndpoint side) P.x0 (u1AS P φm φp E side)
      (u1WS P φm φp E side) (u1HS P φm φp E side) 1 t) / (fun t : ℝ => P.x0 t - outerEndpoint side) :=
    funext (fun t => v1xxTrace_eq_rhsSlope i side t)
  rw [hfun]
  exact hdiv
theorem v1xxTrace_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    Function.Periodic (v1xxTrace P φm φp E side) P.T := by
  intro t
  have hs : (1 : ℝ) ∈ spatialInterval := by norm_num [spatialInterval]
  have hgeo := i.toInputs.h.geometry
  have ha := u1A_periodicT i side 1 hs t
  have hW := u1W_periodicT i side 1 hs t
  have hh := u1H_periodicT i side 1 hs t
  have haS := u1AS_periodicT i side 1 hs t
  have hWS := u1WS_periodicT i side 1 hs t
  have hhS := u1HS_periodicT i side 1 hs t
  have hu : Pullback.RegularSideSolver.sol (u1A P φm φp E side) (u1W P φm φp E side)
      (u1H P φm φp E side) (outerEndpoint side) P.x0 1 (t + P.T) =
      Pullback.RegularSideSolver.sol (u1A P φm φp E side) (u1W P φm φp E side)
        (u1H P φm φp E side) (outerEndpoint side) P.x0 1 t := h2cU_periodicT i side 1 hs t
  have hx0 : P.x0 (t + P.T) = P.x0 t := hgeo.interface_periodic t
  rw [v1xxTrace_eq_rhsSlope i side, v1xxTrace_eq_rhsSlope i side]
  simp only [rhsSlope, ha, hW, hh, haS, hWS, hhS, hu, hx0]
theorem v2xTrace_eq_rhsOf (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (side : Side) (t : ℝ) :
    v2xTrace P φm φp E side t =
      rhsOf (u1A P φm φp E side) (u1W P φm φp E side) (h2Chart P φm φp E side)
        (outerEndpoint side) P.x0 1 t := by
  have hx0 : P.x0 t ∈ sideInterval P side t :=
    x0_mem_sideInterval (i.toInputs.h.geometry.interface_inside t)
  have h := sideDx_eq_chartSlope_outer2Frozen (P := P) (side := side) (t := t) i hx0
  have hne : P.x0 t - outerEndpoint side ≠ 0 :=
    x0_sub_endpoint_ne i.toInputs.h.geometry.interface_inside side t
  simpa only [v2xTrace, chartSlope, div_self hne] using h
theorem v2xTrace_contDiff (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiff ℝ 1 (v2xTrace P φm φp E side) := by
  have ha1 : ContDiffOn ℝ 1 (Function.uncurry (u1A P φm φp E side)) strip :=
    (u1A_contDiffOn_two i side).of_le (by norm_num)
  have hW1 : ContDiffOn ℝ 1 (Function.uncurry (u1W P φm φp E side)) strip :=
    (u1W_contDiffOn_two i side).of_le (by norm_num)
  have hh1 : ContDiffOn ℝ 1 (Function.uncurry (h2Chart P φm φp E side)) strip :=
    h2Chart_contDiffOn_one i side
  have hn : ∀ s ∈ spatialInterval, ∀ t, u1A P φm φp E side s t ≠ 0 := u1A_ne i side
  have hx0 : ContDiff ℝ 1 P.x0 := i.toInputs.hx.of_le (by norm_num)
  have hsol := sol_contDiffOn_one (b := outerEndpoint side) ha1 hW1 hh1 hn hx0
  have hrhs : ContDiffOn ℝ 1
      (Function.uncurry (rhsOf (u1A P φm φp E side) (u1W P φm φp E side)
        (h2Chart P φm φp E side) (outerEndpoint side) P.x0)) strip :=
    (hh1.sub (hW1.mul hsol)).div ha1 (fun p hp => hn p.1 hp.1 p.2)
  have hc : ContDiff ℝ 1 (fun t : ℝ => ((1 : ℝ), t)) := by fun_prop
  have hm : ∀ t : ℝ, ((1 : ℝ), t) ∈ strip := fun t => ⟨by norm_num [spatialInterval], mem_univ t⟩
  have hfun : v2xTrace P φm φp E side = fun t : ℝ =>
      Function.uncurry (rhsOf (u1A P φm φp E side) (u1W P φm φp E side)
        (h2Chart P φm φp E side) (outerEndpoint side) P.x0) ((1 : ℝ), t) :=
    funext (fun t => v2xTrace_eq_rhsOf i side t)
  rw [hfun]
  exact hrhs.comp_contDiff hc hm
theorem v2xTrace_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    Function.Periodic (v2xTrace P φm φp E side) P.T := by
  intro t
  have hgeo := i.toInputs.h.geometry
  have hper := outer2Frozen_periodic i side
  have hx0 : P.x0 (t + P.T) = P.x0 t := hgeo.interface_periodic t
  have hI : sideInterval P side (t + P.T) = sideInterval P side t := by
    cases side <;> simp only [sideInterval, hx0]
  simp only [v2xTrace, sideDx, hI, hx0]
  exact derivWithin_congr (fun z hz => hper _ _ (sideMem_of_sideInterval (P := P) z hz))
    (hper _ _ (mem_sideDomain_x0 i side t))
theorem muxTrace_contDiff (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiff ℝ 1 (muxTrace P φm φp E side) := by
  have hgeo := i.toInputs.h.geometry
  have hmu2 := muSide_contDiffOn_two_closed i side
  have hdir : ContDiffOn ℝ 1
      (direction (sideDomain P side) (Function.uncurry (muSide P φm φp E side)) (1, 0))
      (sideDomain P side) :=
    direction_smooth (uniqueDiff_sideDomain i side) hmu2 (1, 0)
  have hc : ContDiff ℝ 1 (fun t : ℝ => (P.x0 t, t)) :=
    (i.toInputs.hx.of_le (by norm_num)).prodMk contDiff_id
  have hfun : muxTrace P φm φp E side = fun t : ℝ =>
      direction (sideDomain P side) (Function.uncurry (muSide P φm φp E side)) (1, 0) (P.x0 t, t) := by
    funext t
    have hx0 : P.x0 t ∈ sideInterval P side t := x0_mem_sideInterval (hgeo.interface_inside t)
    exact sideDx_eq_direction_of_contDiffOn hgeo.interface_inside
      (hmu2.of_le (by norm_num)) hx0
  rw [hfun]
  exact hdir.comp_contDiff hc (mem_sideDomain_x0 i side)
theorem muxTrace_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    Function.Periodic (muxTrace P φm φp E side) P.T := by
  intro t
  have hgeo := i.toInputs.h.geometry
  have hper := mu_periodic i side
  have hx0 : P.x0 (t + P.T) = P.x0 t := hgeo.interface_periodic t
  have hI : sideInterval P side (t + P.T) = sideInterval P side t := by
    cases side <;> simp only [sideInterval, hx0]
  simp only [muxTrace, sideDx, hI, hx0]
  exact derivWithin_congr (fun z hz => hper _ _ (sideMem_of_sideInterval (P := P) z hz))
    (hper _ _ (mem_sideDomain_x0 i side t))
theorem p1DerivTrace_contDiff (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (fixed : Fixed P φm φp p₀ Qm Qp) :
    ContDiff ℝ 1 (p1DerivTrace P φm φp Qm Qp E) := by
  have hp1 : ContDiff ℝ ((1 : ℕ∞ω) + 1) (p1 P φm φp Qm Qp E) := by
    rw [show ((1 : ℕ∞ω) + 1) = 2 from by norm_num]
    exact p1_c2 i fixed
  exact hp1.deriv' (n := 1)
theorem p1DerivTrace_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (fixed : Fixed P φm φp p₀ Qm Qp) :
    Function.Periodic (p1DerivTrace P φm φp Qm Qp E) P.T :=
  periodic_deriv (physical_first_order_of_fixed i.toInputs fixed).periodic_level
end Rev128SecondOrderBarrier
