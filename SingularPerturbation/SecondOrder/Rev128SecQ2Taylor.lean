import SingularPerturbation.ClosedSideTaylor
import SingularPerturbation.SecondOrder.Rev128SecQ2XixiLimit

set_option autoImplicit false
open Set Filter MeasureTheory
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
theorem eventually_ray_mem_sideInterval {side : Side} {t ξ : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (hξ : ξ ∈ layerDomain side) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), P.x0 t + s * ξ ∈ sideInterval P side t := by
  filter_upwards [eventually_segment_mem_sideDomain (P := P) (side := side) (t := t)
    (ξ := ξ) i] with s hs
  rw [← slice_set_eq_sideInterval (P := P) (side := side) t]
  exact hs ξ ⟨hξ, by constructor <;> linarith⟩
theorem tendsto_ray_sideInterval {side : Side} {t ξ : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (hξ : ξ ∈ layerDomain side) :
    Tendsto (fun s : ℝ => P.x0 t + s * ξ) (𝓝[>] (0 : ℝ))
      (𝓝[sideInterval P side t] (P.x0 t)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_ray_mem_sideInterval i hξ⟩
  have h1 : Tendsto (fun s : ℝ => s * ξ) (𝓝 (0 : ℝ)) (𝓝 (0 * ξ)) := tendsto_id.mul_const ξ
  have h2 : Tendsto (fun s : ℝ => P.x0 t + s * ξ) (𝓝 (0 : ℝ)) (𝓝 (P.x0 t + 0 * ξ)) :=
    tendsto_const_nhds.add h1
  have h3 : P.x0 t + 0 * ξ = P.x0 t := by ring
  rw [h3] at h2
  exact h2.mono_left nhdsWithin_le_nhds
theorem outer_ray_taylor {side : Side} {t ξ : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (hξ : ξ ∈ layerDomain side) :
    Tendsto (fun s => (outer φm φp side (P.x0 t + s * ξ) t
        - outer φm φp side (P.x0 t) t
        - s * (ξ * sideDx P side (outer φm φp side) t (P.x0 t))
        - s ^ 2 * ((2 : ℝ)⁻¹ * ξ ^ 2 * sideDx2 P side (outer φm φp side) t (P.x0 t)))
      / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  set f : ℝ → ℝ := fun y => outer φm φp side y t with hfdef
  set J : Set ℝ := sideInterval P side t with hJdef
  set X : ℝ := P.x0 t with hXdef
  have hXJ : X ∈ J := x0_mem_sideInterval (P := P) (side := side) (t := t)
    (i.toInputs.h.geometry.interface_inside t)
  have hfC : ContDiffOn ℝ 2 f J :=
    ((slice_contDiffOn (P := P) (side := side) (t := t)
      (outer_contDiffOn_three i side))).of_le (by norm_num)
  have hT := Real.taylor_tendsto (f := f) (x₀ := X) (n := 2)
    (sideInterval_convex (P := P) side t) hXJ hfC

  have hray := tendsto_ray_sideInterval (P := P) (side := side) (t := t) (ξ := ξ) i hξ
  have hcomp := hT.comp hray

  have h1 : iteratedDerivWithin 1 f J X = sideDx P side (outer φm φp side) t X := by
    rw [iteratedDerivWithin_one]
    rfl
  have h2 : iteratedDerivWithin 2 f J X = sideDx2 P side (outer φm φp side) t X := by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    rfl

  have hcomp' : Tendsto (fun s : ℝ => ((P.x0 t + s * ξ - X) ^ 2)⁻¹
      * (f (P.x0 t + s * ξ) - taylorWithinEval f 2 J X (P.x0 t + s * ξ)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_inv_mul] using hcomp
  have hpoly : ∀ s : ℝ, taylorWithinEval f 2 J X (P.x0 t + s * ξ)
      = f X + (s * ξ) * sideDx P side (outer φm φp side) t X
        + (((s * ξ) ^ 2 / 2)) * sideDx2 P side (outer φm φp side) t X := by
    intro s
    rw [taylor_two_eval, h1, h2, hXdef]
    ring
  rw [show (fun s : ℝ => ((P.x0 t + s * ξ - X) ^ 2)⁻¹
      * (f (P.x0 t + s * ξ) - taylorWithinEval f 2 J X (P.x0 t + s * ξ)))
      = (fun s : ℝ => (s ^ 2 * ξ ^ 2)⁻¹
      * (f (P.x0 t + s * ξ) - (f X + (s * ξ) * sideDx P side (outer φm φp side) t X
        + (((s * ξ) ^ 2 / 2)) * sideDx2 P side (outer φm φp side) t X))) from by
    funext s
    rw [hpoly s, hXdef]
    ring] at hcomp'
  rcases lt_trichotomy ξ 0 with hneg | hzero | hpos
  · have hξne : ξ ≠ 0 := ne_of_lt hneg
    have hmul : Tendsto (fun s : ℝ => ξ ^ 2 * ((s ^ 2 * ξ ^ 2)⁻¹
        * (f (P.x0 t + s * ξ) - (f X + (s * ξ) * sideDx P side (outer φm φp side) t X
          + (((s * ξ) ^ 2 / 2)) * sideDx2 P side (outer φm φp side) t X))))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := hcomp'.const_mul (ξ ^ 2)
      simpa using h
    refine Tendsto.congr' ?_ hmul
    filter_upwards [eventually_ne_zero_gt] with s hs
    have h1 : s ≠ 0 := hs
    have h2 : ξ ≠ 0 := hξne
    rw [hXdef]
    field_simp
    ring
  · subst hzero
    have hzero' : (fun s : ℝ => (outer φm φp side (P.x0 t + s * 0) t
        - outer φm φp side (P.x0 t) t
        - s * (0 * sideDx P side (outer φm φp side) t (P.x0 t))
        - s ^ 2 * ((2 : ℝ)⁻¹ * 0 ^ 2 * sideDx2 P side (outer φm φp side) t (P.x0 t)))
        / s ^ 2) = fun _ => 0 := by
      funext s
      ring
    rw [hzero']
    exact tendsto_const_nhds
  · have hξne : ξ ≠ 0 := ne_of_gt hpos
    have hmul : Tendsto (fun s : ℝ => ξ ^ 2 * ((s ^ 2 * ξ ^ 2)⁻¹
        * (f (P.x0 t + s * ξ) - (f X + (s * ξ) * sideDx P side (outer φm φp side) t X
          + (((s * ξ) ^ 2 / 2)) * sideDx2 P side (outer φm φp side) t X))))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := hcomp'.const_mul (ξ ^ 2)
      simpa using h
    refine Tendsto.congr' ?_ hmul
    filter_upwards [eventually_ne_zero_gt] with s hs
    have h1 : s ≠ 0 := hs
    have h2 : ξ ≠ 0 := hξne
    rw [hXdef]
    field_simp
    ring
theorem regular1_ray_deriv {side : Side} {t ξ : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (hξ : ξ ∈ layerDomain side) :
    Tendsto (fun s => (regular1 P φm φp E side (P.x0 t + s * ξ) t
        - regular1 P φm φp E side (P.x0 t) t
        - s * (ξ * sideDx P side (regular1 P φm φp E side) t (P.x0 t))) / s)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  set f : ℝ → ℝ := fun y => regular1 P φm φp E side y t with hfdef
  set J : Set ℝ := sideInterval P side t with hJdef
  have hXJ : P.x0 t ∈ J :=
    x0_mem_sideInterval (side := side) (t := t) (i.toInputs.h.geometry.interface_inside t)
  have hfC : ContDiffOn ℝ 1 f J :=
    slice_contDiffOn (P := P) (side := side) (t := t)
      (regular1_contDiffOn_one_closed (side := side) i)
  have hder : HasDerivWithinAt f (sideDx P side (regular1 P φm φp E side) t (P.x0 t)) J (P.x0 t) :=
    ((hfC.differentiableOn (by norm_num)) (P.x0 t) hXJ).hasDerivWithinAt
  rcases lt_trichotomy ξ 0 with hneg | hzero | hpos
  ·
    have hξne : ξ ≠ 0 := ne_of_lt hneg
    have hbase : Tendsto (fun s : ℝ => P.x0 t + s * ξ) (𝓝[>] (0 : ℝ)) (𝓝 (P.x0 t)) :=
      (tendsto_ray_sideInterval (P := P) (side := side) (t := t) (ξ := ξ) i hξ).mono_right
        nhdsWithin_le_nhds
    have hray : Tendsto (fun s : ℝ => P.x0 t + s * ξ) (𝓝[>] (0 : ℝ))
        (𝓝[J \ {P.x0 t}] (P.x0 t)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hbase, ?_⟩
      filter_upwards [eventually_ray_mem_sideInterval (P := P) (side := side) (t := t)
        (ξ := ξ) i hξ, self_mem_nhdsWithin] with s hs hs0
      refine ⟨hs, ?_⟩
      simp only [Set.mem_singleton_iff]
      intro hcon
      have hzero : s * ξ = 0 := by linarith
      rcases mul_eq_zero.mp hzero with h | h
      · exact absurd h (ne_of_gt hs0)
      · exact absurd h hξne
    have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hder).comp hray

    have hmul : Tendsto (fun s : ℝ => ξ * (slope f (P.x0 t) (P.x0 t + s * ξ)
        - sideDx P side (regular1 P φm φp E side) t (P.x0 t)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := (hslope.sub_const (sideDx P side (regular1 P φm φp E side) t (P.x0 t))).const_mul ξ
      simpa using h
    refine Tendsto.congr' ?_ hmul
    filter_upwards [eventually_ne_zero_gt] with s hs
    have hsne : s ≠ 0 := hs
    have hξne' : ξ ≠ 0 := hξne
    have h3 : ξ * s ≠ 0 := mul_ne_zero hξne' hsne
    simp only [slope, vsub_eq_sub, hfdef, smul_eq_mul]
    field_simp
    ring_nf
  ·
    subst hzero
    have hzero' : (fun s : ℝ => (regular1 P φm φp E side (P.x0 t + s * 0) t
        - regular1 P φm φp E side (P.x0 t) t
        - s * (0 * sideDx P side (regular1 P φm φp E side) t (P.x0 t))) / s) = fun _ => 0 := by
      funext s
      ring
    rw [hzero']
    exact tendsto_const_nhds
  ·
    have hξne : ξ ≠ 0 := ne_of_gt hpos
    have hbase : Tendsto (fun s : ℝ => P.x0 t + s * ξ) (𝓝[>] (0 : ℝ)) (𝓝 (P.x0 t)) :=
      (tendsto_ray_sideInterval (P := P) (side := side) (t := t) (ξ := ξ) i hξ).mono_right
        nhdsWithin_le_nhds
    have hray : Tendsto (fun s : ℝ => P.x0 t + s * ξ) (𝓝[>] (0 : ℝ))
        (𝓝[J \ {P.x0 t}] (P.x0 t)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hbase, ?_⟩
      filter_upwards [eventually_ray_mem_sideInterval (P := P) (side := side) (t := t)
        (ξ := ξ) i hξ, self_mem_nhdsWithin] with s hs hs0
      refine ⟨hs, ?_⟩
      simp only [Set.mem_singleton_iff]
      intro hcon
      have hzero : s * ξ = 0 := by linarith
      rcases mul_eq_zero.mp hzero with h | h
      · exact absurd h (ne_of_gt hs0)
      · exact absurd h hξne
    have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hder).comp hray
    have hmul : Tendsto (fun s : ℝ => ξ * (slope f (P.x0 t) (P.x0 t + s * ξ)
        - sideDx P side (regular1 P φm φp E side) t (P.x0 t)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := (hslope.sub_const (sideDx P side (regular1 P φm φp E side) t (P.x0 t))).const_mul ξ
      simpa using h
    refine Tendsto.congr' ?_ hmul
    filter_upwards [eventually_ne_zero_gt] with s hs
    have hsne : s ≠ 0 := hs
    have hξne' : ξ ≠ 0 := hξne
    have h3 : ξ * s ≠ 0 := mul_ne_zero hξne' hsne
    simp only [slope, vsub_eq_sub, hfdef, smul_eq_mul]
    field_simp
    ring_nf
theorem outer2_ray_continuity {side : Side} {D : Pieces} {t ξ : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hO : ContDiffOn ℝ 1 (Function.uncurry (D.outer2 side)) (sideDomain P side))
    (hξ : ξ ∈ layerDomain side) :
    Tendsto (fun s => D.outer2 side (P.x0 t + s * ξ) t - D.outer2 side (P.x0 t) t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hcont : ContinuousOn (fun y => D.outer2 side y t) (sideInterval P side t) :=
    (slice_contDiffOn (P := P) (side := side) (t := t) hO).continuousOn
  have hXJ : P.x0 t ∈ sideInterval P side t :=
    x0_mem_sideInterval (side := side) (t := t) (i.toInputs.h.geometry.interface_inside t)
  have hcomp : Tendsto (fun s => D.outer2 side (P.x0 t + s * ξ) t) (𝓝[>] (0 : ℝ))
      (𝓝 (D.outer2 side (P.x0 t) t)) :=
    Filter.Tendsto.comp (hcont (P.x0 t) hXJ)
      (tendsto_ray_sideInterval (P := P) (side := side) (t := t) (ξ := ξ) i hξ)
  simpa using hcomp.sub_const (D.outer2 side (P.x0 t) t)
theorem centerBase_sq_expansion {side : Side} {D : Pieces} {ξ t p : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hO : ContDiffOn ℝ 1 (Function.uncurry (D.outer2 side)) (sideDomain P side))
    (hξ : ξ ∈ layerDomain side) :
    Tendsto (fun s => (centerBase P φm φp E D side s ξ t p
        - (outer φm φp side (P.x0 t) t + D.Q0 side ξ t p)
        - s * (ξ * sideDx P side (outer φm φp side) t (P.x0 t)
            + regular1 P φm φp E side (P.x0 t) t + D.Q1 side ξ t p)
        - s ^ 2 * ((2 : ℝ)⁻¹ * ξ ^ 2 * sideDx2 P side (outer φm φp side) t (P.x0 t)
            + ξ * sideDx P side (regular1 P φm φp E side) t (P.x0 t)
            + D.outer2 side (P.x0 t) t)) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hA := outer_ray_taylor (P := P) (side := side) (t := t) (ξ := ξ) i hξ
  have hB := regular1_ray_deriv (P := P) (side := side) (t := t) (ξ := ξ) i hξ
  have hC := outer2_ray_continuity (P := P) (side := side) (D := D) (t := t) (ξ := ξ) i hO hξ

  have hfinal : Tendsto (fun s => (outer φm φp side (P.x0 t + s * ξ) t
        - outer φm φp side (P.x0 t) t
        - s * (ξ * sideDx P side (outer φm φp side) t (P.x0 t))
        - s ^ 2 * ((2 : ℝ)⁻¹ * ξ ^ 2 * sideDx2 P side (outer φm φp side) t (P.x0 t)))
        / s ^ 2
      + s * ((regular1 P φm φp E side (P.x0 t + s * ξ) t
        - regular1 P φm φp E side (P.x0 t) t
        - s * (ξ * sideDx P side (regular1 P φm φp E side) t (P.x0 t)))) / s ^ 2
      + (D.outer2 side (P.x0 t + s * ξ) t - D.outer2 side (P.x0 t) t))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h2 : Tendsto (fun s => s * ((regular1 P φm φp E side (P.x0 t + s * ξ) t
        - regular1 P φm φp E side (P.x0 t) t
        - s * (ξ * sideDx P side (regular1 P φm φp E side) t (P.x0 t)))) / s ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      sq_of_div _ hB
    have h := (hA.add h2).add hC
    simpa using h
  refine Tendsto.congr' ?_ hfinal
  filter_upwards [eventually_ne_zero_gt] with s hs
  simp only [centerBase, regPoly]
  field_simp
  ring
end Rev128SecondOrderBarrier
