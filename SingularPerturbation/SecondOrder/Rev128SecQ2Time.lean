import SingularPerturbation.SecondOrder.Rev128SecQ2TimeZero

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
theorem hasFDerivAt_coord {F : ℝ × ℝ → ℝ} {L : (ℝ × ℝ) →L[ℝ] ℝ} {p : ℝ × ℝ}
    (hF : HasFDerivAt F L p) :
    L (1, 0) = deriv (fun y => F (y, p.2)) p.1 ∧ L (0, 1) = deriv (fun σ => F (p.1, σ)) p.2 := by
  constructor
  · have hcurve : HasDerivAt (fun y : ℝ => (y, p.2)) (1, 0) p.1 := by
      simpa using (hasDerivAt_id p.1).prodMk (hasDerivAt_const (c := p.2) p.1)
    have h := hF.comp_hasDerivAt p.1 hcurve
    exact h.deriv.symm
  · have hcurve : HasDerivAt (fun σ : ℝ => (p.1, σ)) (0, 1) p.2 := by
      simpa using (hasDerivAt_const (c := p.1) p.2).prodMk (hasDerivAt_id p.2)
    have h := hF.comp_hasDerivAt p.2 hcurve
    exact h.deriv.symm
theorem isOpen_sideOpen {P : EquationData} (hx0 : Continuous P.x0) (side : Side) :
    IsOpen (sideOpen P side) := by
  have hx : Continuous fun p : ℝ × ℝ => P.x0 p.2 := hx0.comp continuous_snd
  have hlo : IsOpen {p : ℝ × ℝ | (-1 : ℝ) < p.1} :=
    isOpen_lt continuous_const continuous_fst
  have hhi : IsOpen {p : ℝ × ℝ | p.1 < (1 : ℝ)} := isOpen_lt continuous_fst continuous_const
  have hlt : IsOpen {p : ℝ × ℝ | p.1 < P.x0 p.2} := isOpen_lt continuous_fst hx
  have hgt : IsOpen {p : ℝ × ℝ | P.x0 p.2 < p.1} := isOpen_lt hx continuous_fst
  cases side with
  | minus =>
    have h : leftOpen P.x0 = {p : ℝ × ℝ | (-1 : ℝ) < p.1} ∩ {p : ℝ × ℝ | p.1 < P.x0 p.2} := by
      ext p
      exact Iff.rfl
    rw [sideOpen, h]
    exact hlo.inter hlt
  | plus =>
    have h : rightOpen P.x0 = {p : ℝ × ℝ | P.x0 p.2 < p.1} ∩ {p : ℝ × ℝ | p.1 < (1 : ℝ)} := by
      ext p
      exact Iff.rfl
    rw [sideOpen, h]
    exact hgt.inter hhi
theorem eventually_mem_sideOpen {side : Side} (i : SecondBarrierInputsSimple P φm φp p₀ E)
    {ξ : ℝ} (hξ : ξ ∈ layerDomain side) (hξ0 : ξ ≠ 0) (t : ℝ) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), (P.x0 t + s * ξ, t) ∈ sideOpen P side := by
  have hgeo := i.toInputs.h.geometry.interface_inside t
  have hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), (0 : ℝ) < s := self_mem_nhdsWithin

  have key : ∀ c : ℝ, Tendsto (fun s : ℝ => s * c) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    intro c
    have hcont : Continuous fun s : ℝ => s * c := continuous_id.mul_const _
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  cases side with
  | minus =>
    have hlt : ξ < 0 := lt_of_le_of_ne hξ hξ0
    have hX : -1 < P.x0 t := hgeo.1
    have hS : ∀ᶠ s in 𝓝[>] (0 : ℝ), s * (-ξ) < P.x0 t + 1 :=
      (key (-ξ)).eventually (eventually_lt_nhds (by linarith))
    filter_upwards [hpos, hS] with s hs hsm
    refine ⟨?_, ?_⟩
    · nlinarith [hs, hlt, hsm]
    · nlinarith [hs, hlt]
  | plus =>
    have hgt : 0 < ξ := lt_of_le_of_ne hξ (Ne.symm hξ0)
    have hX : P.x0 t < 1 := hgeo.2
    have hS : ∀ᶠ s in 𝓝[>] (0 : ℝ), s * ξ < 1 - P.x0 t :=
      (key ξ).eventually (eventually_lt_nhds (by linarith))
    filter_upwards [hpos, hS] with s hs hsm
    refine ⟨?_, ?_⟩
    · nlinarith [hs, hgt]
    · nlinarith [hs, hgt, hsm]
theorem slice_t_hasDeriv {F : ℝ → ℝ → ℝ} {side : Side} {s ξ t : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (sideDomain P side))
    (hx : (P.x0 t + s * ξ, t) ∈ sideOpen P side) :
    HasDerivAt (fun τ => F (P.x0 τ + s * ξ) τ)
      (deriv P.x0 t * deriv (fun y => F y t) (P.x0 t + s * ξ)
        + deriv (fun σ => F (P.x0 t + s * ξ) σ) t) t := by

  have hopen : sideOpen P side ⊆ sideDomain P side := by
    intro p hp
    exact sideOpen_subset_sideDomain P side hp
  have hopenNhds : sideOpen P side ∈ 𝓝 (P.x0 t + s * ξ, t) :=
    (isOpen_sideOpen (P := P) i.toInputs.hx.continuous side).mem_nhds hx
  have hnhds : sideDomain P side ∈ 𝓝 (P.x0 t + s * ξ, t) :=
    Filter.mem_of_superset hopenNhds hopen
  have hFd : HasFDerivAt (Function.uncurry F) (fderiv ℝ (Function.uncurry F) (P.x0 t + s * ξ, t))
      (P.x0 t + s * ξ, t) :=
    ((hF.contDiffAt hnhds).differentiableAt (by norm_num)).hasFDerivAt

  have hx0 : HasDerivAt P.x0 (deriv P.x0 t) t :=
    (i.toInputs.hx.differentiable (by norm_num) t).hasDerivAt
  let g : ℝ → ℝ × ℝ := fun τ => (P.x0 τ + s * ξ, τ)
  have hcurve : HasDerivAt g (deriv P.x0 t, 1) t := by
    have h1 : HasDerivAt (fun τ : ℝ => P.x0 τ + s * ξ) (deriv P.x0 t) t := hx0.add_const _
    have h2 : HasDerivAt (fun τ : ℝ => τ) (1 : ℝ) t := hasDerivAt_id t
    exact h1.prodMk h2
  have hgt : g t = (P.x0 t + s * ξ, t) := rfl
  have hFdg : HasFDerivAt (Function.uncurry F) (fderiv ℝ (Function.uncurry F) (P.x0 t + s * ξ, t))
      (g t) := by
    rw [hgt]
    exact hFd
  have hcompW : HasDerivWithinAt (fun τ => Function.uncurry F (g τ))
      ((fderiv ℝ (Function.uncurry F) (P.x0 t + s * ξ, t)) (deriv P.x0 t, 1)) univ t :=
    hFdg.hasFDerivWithinAt.comp_hasDerivWithinAt_of_eq (f := g) t hcurve.hasDerivWithinAt
      (mapsTo_univ _ _) (by rfl)
  have hcomp : HasDerivAt (fun τ => Function.uncurry F (g τ))
      ((fderiv ℝ (Function.uncurry F) (P.x0 t + s * ξ, t)) (deriv P.x0 t, 1)) t :=
    hasDerivWithinAt_univ.mp hcompW

  obtain ⟨hc1, hc2⟩ := hasFDerivAt_coord hFd
  have hval : (fderiv ℝ (Function.uncurry F) (P.x0 t + s * ξ, t)) (deriv P.x0 t, 1)
      = deriv P.x0 t * deriv (fun y => F y t) (P.x0 t + s * ξ)
        + deriv (fun σ => F (P.x0 t + s * ξ) σ) t := by
    have hv : ((deriv P.x0 t, (1 : ℝ)) : ℝ × ℝ)
        = deriv P.x0 t • ((1, 0) : ℝ × ℝ) + ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    calc (fderiv ℝ (Function.uncurry F) (P.x0 t + s * ξ, t)) (deriv P.x0 t, 1)
        = (fderiv ℝ (Function.uncurry F) (P.x0 t + s * ξ, t))
            (deriv P.x0 t • ((1, 0) : ℝ × ℝ) + ((0, 1) : ℝ × ℝ)) := by rw [hv]
      _ = deriv P.x0 t * (fderiv ℝ (Function.uncurry F) (P.x0 t + s * ξ, t)) (1, 0)
            + (fderiv ℝ (Function.uncurry F) (P.x0 t + s * ξ, t)) (0, 1) := by
          rw [map_add, map_smul, smul_eq_mul]
      _ = deriv P.x0 t * deriv (fun y => F y t) (P.x0 t + s * ξ)
            + deriv (fun σ => F (P.x0 t + s * ξ) σ) t := by
          simp only [Function.uncurry_apply_pair] at hc1 hc2
          rw [hc1, hc2]
  rw [hval] at hcomp
  simpa only [Function.uncurry_apply_pair, Function.comp_def, g] using hcomp
theorem centerBase_t_hasDeriv {D : Pieces} {side : Side} {s ξ t p : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hO : ContDiffOn ℝ 1 (Function.uncurry (D.outer2 side)) (sideDomain P side))
    (hx : (P.x0 t + s * ξ, t) ∈ sideOpen P side)
    (hQ0 : HasDerivAt (fun σ => D.Q0 side ξ σ p) (familyT (D.Q0 side) ξ t p) t)
    (hQ1 : HasDerivAt (fun σ => D.Q1 side ξ σ p) (familyT (D.Q1 side) ξ t p) t) :
    HasDerivAt (fun τ => centerBase P φm φp E D side s ξ τ p)
      (deriv P.x0 t * (deriv (fun y => outer φm φp side y t) (P.x0 t + s * ξ)
          + s * deriv (fun y => regular1 P φm φp E side y t) (P.x0 t + s * ξ)
          + s ^ 2 * deriv (fun y => D.outer2 side y t) (P.x0 t + s * ξ))
        + (deriv (fun σ => outer φm φp side (P.x0 t + s * ξ) σ) t
          + s * deriv (fun σ => regular1 P φm φp E side (P.x0 t + s * ξ) σ) t
          + s ^ 2 * deriv (fun σ => D.outer2 side (P.x0 t + s * ξ) σ) t)
        + familyT (D.Q0 side) ξ t p + s * familyT (D.Q1 side) ξ t p) t := by
  have hφ := slice_t_hasDeriv (P := P) (side := side) (F := outer φm φp side) (s := s) (ξ := ξ)
    (t := t) i ((outer_contDiffOn_three i side).of_le (by norm_num)) hx
  have h1 := slice_t_hasDeriv (P := P) (side := side) (F := regular1 P φm φp E side) (s := s)
    (ξ := ξ) (t := t) i (regular1_contDiffOn_one_closed i) hx
  have h2 := slice_t_hasDeriv (P := P) (side := side) (F := D.outer2 side) (s := s) (ξ := ξ)
    (t := t) i hO hx
  have hreg := (hφ.add (h1.const_mul s)).add (h2.const_mul (s ^ 2))
  have hlayer := hQ0.add (hQ1.const_mul s)
  have hsum := hreg.add hlayer
  have hfun : (fun τ => centerBase P φm φp E D side s ξ τ p)
      = fun τ => (outer φm φp side (P.x0 τ + s * ξ) τ
          + s * regular1 P φm φp E side (P.x0 τ + s * ξ) τ
          + s ^ 2 * D.outer2 side (P.x0 τ + s * ξ) τ)
        + (D.Q0 side ξ τ p + s * D.Q1 side ξ τ p) := by
    funext τ
    simp only [centerBase, regPoly]
    ring
  rw [hfun]
  convert hsum using 1
  ring
end Rev128SecondOrderBarrier
