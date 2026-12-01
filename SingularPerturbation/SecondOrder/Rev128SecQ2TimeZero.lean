import SingularPerturbation.SecondOrder.Rev128SecQ2Xixi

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
theorem centerBase_at_zero {D : Pieces} {side : Side} {s t p : ℝ}
    (hQ0 : D.Q0 side 0 t p = p - outer φm φp side (P.x0 t) t)
    (hQ1 : D.Q1 side 0 t p = -regular1 P φm φp E side (P.x0 t) t) :
    centerBase P φm φp E D side s 0 t p = p + s ^ 2 * D.outer2 side (P.x0 t) t := by
  simp only [centerBase, regPoly, hQ0, hQ1]
  ring
theorem centerBase_at_zero_fun {D : Pieces} {side : Side} {s t p : ℝ}
    (hQ0 : ∀ᶠ τ in 𝓝 t, D.Q0 side 0 τ p = p - outer φm φp side (P.x0 τ) τ)
    (hQ1 : ∀ᶠ τ in 𝓝 t, D.Q1 side 0 τ p = -regular1 P φm φp E side (P.x0 τ) τ) :
    (fun τ => centerBase P φm φp E D side s 0 τ p)
      =ᶠ[𝓝 t] fun τ => p + s ^ 2 * D.outer2 side (P.x0 τ) τ := by
  filter_upwards [hQ0, hQ1] with τ h0 h1
  exact centerBase_at_zero (P := P) (side := side) (s := s) (t := τ) (p := p) h0 h1
theorem outer2Frozen_trace_contDiff {side : Side}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiff ℝ 1 (fun τ => outer2Frozen P φm φp E side (P.x0 τ) τ) := by
  have hF := outer2Frozen_contDiffOn_one_closed (P := P) (side := side) i
  have hc : ContDiff ℝ 1 (fun τ : ℝ => (P.x0 τ, τ)) := by
    have hx1 : ContDiff ℝ 1 P.x0 := i.toInputs.hx.of_le (by norm_num)
    exact hx1.prodMk contDiff_id
  have hmap : MapsTo (fun τ : ℝ => (P.x0 τ, τ)) univ (sideDomain P side) := by
    intro τ _
    cases side with
    | minus => exact interface_mem_left i τ
    | plus => exact interface_mem_right i τ
  have h := hF.comp hc.contDiffOn hmap
  simpa only [contDiffOn_univ, Function.comp_def, Function.uncurry_apply_pair] using h
theorem Q0cand_t_at_zero (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t p : ℝ)
    (htube : ∀ᶠ τ in 𝓝 t,
      outer φm φp .minus (P.x0 τ) τ < p ∧ p < outer φm φp .plus (P.x0 τ) τ) :
    familyT (Q0cand P φm φp side) 0 t p
      = -deriv (fun τ => outer φm φp side (P.x0 τ) τ) t := by
  have hev : (fun τ => Q0cand P φm φp side 0 τ p)
      =ᶠ[𝓝 t] fun τ => p - outer φm φp side (P.x0 τ) τ := by
    filter_upwards [htube] with τ hτ
    exact Q0cand_boundary i side τ p hτ.1 hτ.2
  have hd : DifferentiableAt ℝ (fun τ => outer φm φp side (P.x0 τ) τ) t :=
    (outer_trace_contDiff i side).differentiable (by norm_num) t
  calc familyT (Q0cand P φm φp side) 0 t p
      = deriv (fun τ => Q0cand P φm φp side 0 τ p) t := rfl
    _ = deriv (fun τ => p - outer φm φp side (P.x0 τ) τ) t := hev.deriv_eq
    _ = -deriv (fun τ => outer φm φp side (P.x0 τ) τ) t := by rw [deriv_const_sub]
theorem trace_add_Q0t_at_zero (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t p : ℝ)
    (htube : ∀ᶠ τ in 𝓝 t,
      outer φm φp .minus (P.x0 τ) τ < p ∧ p < outer φm φp .plus (P.x0 τ) τ) :
    deriv (fun τ => outer φm φp side (P.x0 τ) τ) t + familyT (Q0cand P φm φp side) 0 t p = 0 := by
  rw [Q0cand_t_at_zero i side t p htube]
  ring
theorem centerBase_t_zero_limit {D : Pieces} {side : Side} {t p : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hQ0 : ∀ᶠ τ in 𝓝 t, D.Q0 side 0 τ p = p - outer φm φp side (P.x0 τ) τ)
    (hQ1 : ∀ᶠ τ in 𝓝 t, D.Q1 side 0 τ p = -regular1 P φm φp E side (P.x0 τ) τ)
    (hO : D.outer2 side = outer2Frozen P φm φp E side) :
    Tendsto (fun s => deriv (fun τ => centerBase P φm φp E D side s 0 τ p) t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have htrace : DifferentiableAt ℝ (fun τ => D.outer2 side (P.x0 τ) τ) t := by
    rw [hO]
    exact (outer2Frozen_trace_contDiff (P := P) (side := side) i).differentiable
      (by norm_num) t
  have hev : ∀ s, deriv (fun τ => centerBase P φm φp E D side s 0 τ p) t
        = s ^ 2 * deriv (fun τ => D.outer2 side (P.x0 τ) τ) t := by
    intro s
    have h2 : (fun τ => centerBase P φm φp E D side s 0 τ p)
        =ᶠ[𝓝 t] fun τ => p + s ^ 2 * D.outer2 side (P.x0 τ) τ :=
      centerBase_at_zero_fun (P := P) (side := side) (s := s) (t := t) (p := p) hQ0 hQ1
    rw [h2.deriv_eq]
    have h1 : HasDerivAt (fun τ => D.outer2 side (P.x0 τ) τ)
        (deriv (fun τ => D.outer2 side (P.x0 τ) τ) t) t := htrace.hasDerivAt
    have hd : HasDerivAt (fun τ => p + s ^ 2 * D.outer2 side (P.x0 τ) τ)
        (s ^ 2 * deriv (fun τ => D.outer2 side (P.x0 τ) τ) t) t := by
      have := (h1.const_mul (s ^ 2)).const_add p
      simpa only [id_eq] using this
    exact hd.deriv
  have hlim : Tendsto (fun s => s ^ 2 * deriv (fun τ => D.outer2 side (P.x0 τ) τ) t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hcont : Continuous (fun s : ℝ => s ^ 2) := continuous_pow 2
      simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    simpa using h1.mul_const (deriv (fun τ => D.outer2 side (P.x0 τ) τ) t)
  refine hlim.congr' ?_
  filter_upwards [] with s
  exact (hev s).symm
end Rev128SecondOrderBarrier
