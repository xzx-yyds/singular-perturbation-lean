import SingularPerturbation.SecondOrder.Rev128SecQ2TimeFull

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularSideSolver
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.SideJets
open ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
theorem directionT_continuousOn {side : Side} {F : ℝ → ℝ → ℝ}
    (hud : UniqueDiffOn ℝ (sideDomain P side))
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (sideDomain P side)) :
    ContinuousOn (directionT (P := P) side F) (sideDomain P side) := by
  have h := (hF.continuousOn_fderivWithin hud le_rfl).clm_apply
    (continuousOn_const (c := ((0, 1) : ℝ × ℝ)))
  refine h.congr ?_
  intro q _
  rfl
theorem interior_sideInterval_eq_sideOpen {side : Side} (t : ℝ) :
    interior (sideInterval P side t) = {x : ℝ | (x, t) ∈ sideOpen P side} := by
  cases side with
  | minus =>
    have h1 : sideInterval P .minus t = Icc (-1) (P.x0 t) := rfl
    rw [h1, interior_Icc]
    rfl
  | plus =>
    have h1 : sideInterval P .plus t = Icc (P.x0 t) 1 := rfl
    rw [h1, interior_Icc]
    rfl
theorem field_t_tendsto {F : ℝ → ℝ → ℝ} {side : Side} {ξ t : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (sideDomain P side))
    (hξ : ξ ∈ layerDomain side) (hξ0 : ξ ≠ 0) :
    Tendsto (fun s => deriv (fun τ => F (P.x0 τ + s * ξ) τ) t) (𝓝[>] (0 : ℝ))
      (𝓝 (deriv P.x0 t * sideDx P side F t (P.x0 t) + directionT (P := P) side F (P.x0 t, t))) := by
  have hmem := eventually_mem_sideOpen (P := P) (side := side) i hξ hξ0 t

  have hEq : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      deriv (fun τ => F (P.x0 τ + s * ξ) τ) t
        = deriv P.x0 t * deriv (fun y => F y t) (P.x0 t + s * ξ)
          + deriv (fun σ => F (P.x0 t + s * ξ) σ) t := by
    filter_upwards [hmem] with s hs
    exact (slice_t_hasDeriv (P := P) (side := side) (F := F) (s := s) (ξ := ξ) (t := t) i hF hs).deriv

  have hcurve : Tendsto (fun s : ℝ => P.x0 t + s * ξ) (𝓝[>] (0 : ℝ)) (𝓝 (P.x0 t)) := by
    have hcont : Continuous fun s : ℝ => P.x0 t + s * ξ :=
      continuous_const.add (continuous_id.mul_const ξ)
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcurvePair : Tendsto (fun s : ℝ => (P.x0 t + s * ξ, t)) (𝓝[>] (0 : ℝ)) (𝓝 (P.x0 t, t)) := by
    have h2 : Tendsto (fun _ : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 t) := tendsto_const_nhds
    simpa only [nhds_prod_eq] using hcurve.prodMk h2
  have hmemD : ∀ᶠ s in 𝓝[>] (0 : ℝ), (P.x0 t + s * ξ, t) ∈ sideDomain P side := by
    filter_upwards [hmem] with s hs
    exact sideOpen_subset_sideDomain P side hs
  have hmemI : ∀ᶠ s in 𝓝[>] (0 : ℝ), P.x0 t + s * ξ ∈ sideInterval P side t := by
    filter_upwards [hmem] with s hs
    rw [← slice_set_eq_sideInterval (P := P) (side := side) t]
    exact sideOpen_subset_sideDomain P side hs
  have hintI : ∀ᶠ s in 𝓝[>] (0 : ℝ), P.x0 t + s * ξ ∈ interior (sideInterval P side t) := by
    filter_upwards [hmem] with s hs
    rw [interior_sideInterval_eq_sideOpen]
    exact hs
  have hmemD0 : (P.x0 t, t) ∈ sideDomain P side := by
    cases side with
    | minus => exact interface_mem_left i t
    | plus => exact interface_mem_right i t
  have hXmem : P.x0 t ∈ sideInterval P side t := by
    have hgeo := i.toInputs.h.geometry.interface_inside t
    cases side with
    | minus => exact ⟨hgeo.1.le, le_rfl⟩
    | plus => exact ⟨le_rfl, hgeo.2.le⟩

  have hside : ContinuousOn (sideDx P side F t) (sideInterval P side t) :=
    sideDx_continuousOn (P := P) (side := side) (t := t) (F := F)
      i.toInputs.h.geometry.interface_inside hF (n := 1) (by norm_num)
  have hdx : Tendsto (fun s => deriv (fun y => F y t) (P.x0 t + s * ξ)) (𝓝[>] (0 : ℝ))
      (𝓝 (sideDx P side F t (P.x0 t))) := by
    have hcurveW : Tendsto (fun s : ℝ => P.x0 t + s * ξ) (𝓝[>] (0 : ℝ))
        (𝓝[sideInterval P side t] (P.x0 t)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hcurve, hmemI⟩
    have hcont : Tendsto (fun s : ℝ => sideDx P side F t (P.x0 t + s * ξ)) (𝓝[>] (0 : ℝ))
        (𝓝 (sideDx P side F t (P.x0 t))) :=
      (show Tendsto (sideDx P side F t) (𝓝[sideInterval P side t] (P.x0 t))
        (𝓝 (sideDx P side F t (P.x0 t))) from hside (P.x0 t) hXmem).comp hcurveW
    refine hcont.congr' ?_
    filter_upwards [hintI] with s hs
    exact sideDx_eq_deriv (P := P) (side := side) (t := t) (F := F) hs

  have hdirT : ContinuousOn (directionT (P := P) side F) (sideDomain P side) :=
    directionT_continuousOn (P := P) (side := side) (uniqueDiff_sideDomain i side) hF
  have hdt : Tendsto (fun s => deriv (fun σ => F (P.x0 t + s * ξ) σ) t) (𝓝[>] (0 : ℝ))
      (𝓝 (directionT (P := P) side F (P.x0 t, t))) := by
    have hcurvePairW : Tendsto (fun s : ℝ => (P.x0 t + s * ξ, t)) (𝓝[>] (0 : ℝ))
        (𝓝[sideDomain P side] (P.x0 t, t)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hcurvePair, hmemD⟩
    have hcont : Tendsto (fun s : ℝ => directionT (P := P) side F (P.x0 t + s * ξ, t))
        (𝓝[>] (0 : ℝ)) (𝓝 (directionT (P := P) side F (P.x0 t, t))) :=
      (show Tendsto (directionT (P := P) side F) (𝓝[sideDomain P side] (P.x0 t, t))
        (𝓝 (directionT (P := P) side F (P.x0 t, t))) from hdirT _ hmemD0).comp hcurvePairW
    refine hcont.congr' ?_
    filter_upwards [hmem] with s hs
    exact (deriv_eq_directionT (P := P) (side := side) (F := F) i hF hs).symm

  have hsum : Tendsto (fun s => deriv P.x0 t * deriv (fun y => F y t) (P.x0 t + s * ξ)
      + deriv (fun σ => F (P.x0 t + s * ξ) σ) t) (𝓝[>] (0 : ℝ))
      (𝓝 (deriv P.x0 t * sideDx P side F t (P.x0 t) + directionT (P := P) side F (P.x0 t, t))) :=
    (hdx.const_mul (deriv P.x0 t)).add hdt
  refine hsum.congr' ?_
  filter_upwards [hEq] with s hs
  exact hs.symm
theorem centerBase_t_limit {D : Pieces} {side : Side} {t p : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hO : ContDiffOn ℝ 1 (Function.uncurry (D.outer2 side)) (sideDomain P side))
    (hQ0t : ∀ ξ : ℝ, ξ ∈ layerDomain side →
      HasDerivAt (fun σ => D.Q0 side ξ σ p) (familyT (D.Q0 side) ξ t p) t)
    (hQ1t : ∀ ξ : ℝ, ξ ∈ layerDomain side →
      HasDerivAt (fun σ => D.Q1 side ξ σ p) (familyT (D.Q1 side) ξ t p) t)
    (hQ0law : ∀ᶠ τ in 𝓝 t, D.Q0 side 0 τ p = p - outer φm φp side (P.x0 τ) τ)
    (hQ1law : ∀ᶠ τ in 𝓝 t, D.Q1 side 0 τ p = -regular1 P φm φp E side (P.x0 τ) τ)
    (hOeq : D.outer2 side = outer2Frozen P φm φp E side)
    {ξ : ℝ} (hξ : ξ ∈ layerDomain side) :
    Tendsto (fun s => deriv (fun τ => centerBase P φm φp E D side s ξ τ p) t) (𝓝[>] (0 : ℝ))
      (𝓝 (deriv (fun τ => outer φm φp side (P.x0 τ) τ) t + familyT (D.Q0 side) ξ t p)) := by
  rcases eq_or_ne ξ 0 with h0 | hne
  ·
    subst h0
    have hz := centerBase_t_zero_limit (P := P) (side := side) (D := D) (t := t) (p := p) i
      hQ0law hQ1law hOeq

    have hQ0t0 : familyT (D.Q0 side) 0 t p = -deriv (fun τ => outer φm φp side (P.x0 τ) τ) t := by
      have hev : (fun τ => D.Q0 side 0 τ p) =ᶠ[𝓝 t]
          fun τ => p - outer φm φp side (P.x0 τ) τ := by
        filter_upwards [hQ0law] with τ hτ
        exact hτ
      have hd : DifferentiableAt ℝ (fun τ => outer φm φp side (P.x0 τ) τ) t :=
        (outer_trace_contDiff i side).differentiable (by norm_num) t
      calc familyT (D.Q0 side) 0 t p = deriv (fun τ => D.Q0 side 0 τ p) t := rfl
        _ = deriv (fun τ => p - outer φm φp side (P.x0 τ) τ) t := hev.deriv_eq
        _ = -deriv (fun τ => outer φm φp side (P.x0 τ) τ) t := by
          rw [deriv_const_sub]
    have hzero : deriv (fun τ => outer φm φp side (P.x0 τ) τ) t + familyT (D.Q0 side) 0 t p = 0 := by
      rw [hQ0t0]; ring
    rw [hzero]
    simpa using hz
  ·
    have hφlim := field_t_tendsto (P := P) (side := side) (F := outer φm φp side) (ξ := ξ) (t := t) i
      ((outer_contDiffOn_three i side).of_le (by norm_num)) hξ hne
    have h1lim := field_t_tendsto (P := P) (side := side) (F := regular1 P φm φp E side) (ξ := ξ)
      (t := t) i (regular1_contDiffOn_one_closed i) hξ hne
    have h2lim := field_t_tendsto (P := P) (side := side) (F := D.outer2 side) (ξ := ξ) (t := t) i
      hO hξ hne

    have hmem := eventually_mem_sideOpen (P := P) (side := side) i hξ hne t
    have hEq : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        deriv (fun τ => centerBase P φm φp E D side s ξ τ p) t
          = deriv (fun τ => outer φm φp side (P.x0 τ + s * ξ) τ) t
            + s * deriv (fun τ => regular1 P φm φp E side (P.x0 τ + s * ξ) τ) t
            + s ^ 2 * deriv (fun τ => D.outer2 side (P.x0 τ + s * ξ) τ) t
            + familyT (D.Q0 side) ξ t p + s * familyT (D.Q1 side) ξ t p := by
      filter_upwards [hmem] with s hs
      have hd := (centerBase_t_hasDeriv (P := P) (side := side) (D := D) (s := s) (ξ := ξ) (t := t)
        (p := p) i hO hs (hQ0t ξ hξ) (hQ1t ξ hξ)).deriv
      have hφ' := (slice_t_hasDeriv (P := P) (side := side) (F := outer φm φp side) (s := s)
        (ξ := ξ) (t := t) i ((outer_contDiffOn_three i side).of_le (by norm_num)) hs).deriv
      have h1' := (slice_t_hasDeriv (P := P) (side := side) (F := regular1 P φm φp E side) (s := s)
        (ξ := ξ) (t := t) i (regular1_contDiffOn_one_closed i) hs).deriv
      have h2' := (slice_t_hasDeriv (P := P) (side := side) (F := D.outer2 side) (s := s)
        (ξ := ξ) (t := t) i hO hs).deriv
      rw [hd, hφ', h1', h2']
      ring

    have hzero1 : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hcont : Continuous fun s : ℝ => s := continuous_id
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hzero2 : Tendsto (fun s : ℝ => s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hcont : Continuous fun s : ℝ => s ^ 2 := continuous_pow 2
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have h1z : Tendsto (fun s : ℝ => s * deriv (fun τ => regular1 P φm φp E side (P.x0 τ + s * ξ) τ) t)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h : Tendsto (fun s : ℝ => s * deriv (fun τ => regular1 P φm φp E side (P.x0 τ + s * ξ) τ) t)
          (𝓝[>] (0 : ℝ)) (𝓝 (0 * (deriv P.x0 t * sideDx P side (regular1 P φm φp E side) t (P.x0 t)
            + directionT (P := P) side (regular1 P φm φp E side) (P.x0 t, t)))) :=
        hzero1.mul h1lim
      simpa using h
    have h2z : Tendsto (fun s : ℝ => s ^ 2 * deriv (fun τ => D.outer2 side (P.x0 τ + s * ξ) τ) t)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h : Tendsto (fun s : ℝ => s ^ 2 * deriv (fun τ => D.outer2 side (P.x0 τ + s * ξ) τ) t)
          (𝓝[>] (0 : ℝ)) (𝓝 (0 * (deriv P.x0 t * sideDx P side (D.outer2 side) t (P.x0 t)
            + directionT (P := P) side (D.outer2 side) (P.x0 t, t)))) :=
        hzero2.mul h2lim
      simpa using h
    have hQ1z : Tendsto (fun s : ℝ => s * familyT (D.Q1 side) ξ t p) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hzero1.mul_const (familyT (D.Q1 side) ξ t p)
    have hsum : Tendsto (fun s : ℝ => deriv (fun τ => outer φm φp side (P.x0 τ + s * ξ) τ) t
        + s * deriv (fun τ => regular1 P φm φp E side (P.x0 τ + s * ξ) τ) t
        + s ^ 2 * deriv (fun τ => D.outer2 side (P.x0 τ + s * ξ) τ) t
        + familyT (D.Q0 side) ξ t p + s * familyT (D.Q1 side) ξ t p) (𝓝[>] (0 : ℝ))
        (𝓝 (deriv P.x0 t * sideDx P side (outer φm φp side) t (P.x0 t)
          + directionT (P := P) side (outer φm φp side) (P.x0 t, t)
          + familyT (D.Q0 side) ξ t p)) := by
      have hc : Tendsto (fun _ : ℝ => familyT (D.Q0 side) ξ t p) (𝓝[>] (0 : ℝ))
          (𝓝 (familyT (D.Q0 side) ξ t p)) := tendsto_const_nhds
      have h := (((hφlim.add h1z).add h2z).add hc).add hQ1z
      simpa only [zero_add, add_zero] using h
    have hval : deriv P.x0 t * sideDx P side (outer φm φp side) t (P.x0 t)
        + directionT (P := P) side (outer φm φp side) (P.x0 t, t)
        = deriv (fun τ => outer φm φp side (P.x0 τ) τ) t :=
      ((trace_deriv_eq (P := P) (side := side) (F := outer φm φp side) (t := t) i
        ((outer_contDiffOn_three i side).of_le (by norm_num))).deriv).symm
    rw [hval] at hsum
    refine hsum.congr' ?_
    filter_upwards [hEq] with s hs
    exact hs.symm
end Rev128SecondOrderBarrier
