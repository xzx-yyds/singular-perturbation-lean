import SingularPerturbation.SecondOrder.Rev128SecQ2LayerJets
import SingularPerturbation.SecondOrder.Rev128SecQ2Scalars
import SingularPerturbation.SecondOrder.Rev128SecQ2TimeLimit
import SingularPerturbation.SecondOrder.Rev128SecQ2XixiLimit

set_option autoImplicit false
set_option linter.unusedSimpArgs false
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
set_option maxHeartbeats 4000000 in
theorem scaledOp_peano {side : Side} {D : Pieces} {q q' r : ℝ} {ξ t p : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hO : ContDiffOn ℝ 1 (Function.uncurry (D.outer2 side)) (sideDomain P side))
    (hQ0 : ∀ s, D.Q0 s = Q0cand P φm φp s)
    (hQ1 : D.Q1 side = Q1cand P φm φp q q' E side)
    (hQ0c : FamilyClass (layerDomain side) p₀ r (D.Q0 side))
    (hQ1c : FamilyClass (layerDomain side) p₀ r (D.Q1 side))
    (hS2 : ContDiffOn ℝ 1 (sideDx P side (D.outer2 side) t) (sideInterval P side t))
    (hQ0t : ∀ x : ℝ, x ∈ layerDomain side →
      HasDerivAt (fun σ => D.Q0 side x σ p) (familyT (D.Q0 side) x t p) t)
    (hQ1t : ∀ x : ℝ, x ∈ layerDomain side →
      HasDerivAt (fun σ => D.Q1 side x σ p) (familyT (D.Q1 side) x t p) t)
    (hQ0p : ∀ x : ℝ, x ∈ layerDomain side →
      HasDerivAt (fun σ => D.Q0 side x t σ) (familyP (D.Q0 side) x t p) p)
    (hQ1p : ∀ x : ℝ, x ∈ layerDomain side →
      HasDerivAt (fun σ => D.Q1 side x t σ) (familyP (D.Q1 side) x t p) p)
    (hp0c : Continuous p₀)
    (hQ0law : ∀ τ : ℝ, |p - p₀ τ| < r → D.Q0 side 0 τ p = p - outer φm φp side (P.x0 τ) τ)
    (hQ1law : ∀ τ : ℝ, |p - p₀ τ| < r → D.Q1 side 0 τ p = -regular1 P φm φp E side (P.x0 τ) τ)
    (hOeq : D.outer2 side = outer2Frozen P φm φp E side)
    (hq : 0 < q) (hq' : 0 < q')
    (hg : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t)
    (ht : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t)
    (hrr : r ≤ min (q / 2) (q' / 2))
    (hξ : ξ ∈ layerDomain side) (hp : |p - p₀ t| < r) :
    Tendsto (fun s : ℝ => (scaledOp P side p₀ (centerBase P φm φp E D side) s ξ t p
        - (q2Scalars (p₀ := p₀) P φm φp D E side ξ t p).C2 * s ^ 2) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hgeo := i.toInputs.h.geometry
  have hE : 0 < E := i.toInputs.hE
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have htube : outer φm φp .minus (P.x0 t) t < p ∧ p < outer φm φp .plus (P.x0 t) t :=
    ht t p hp

  set sc : Q2Scalars := q2Scalars (p₀ := p₀) P φm φp D E side ξ t p with hsc
  set b3 : (ℝ × ℝ) × ℝ := base3 P φm φp D side ξ t p with hb3
  set A1p : ℝ := coefA1 P E side t b3 ξ (Bcoef P φm φp D E side ξ t p) with hA1p
  set A2p : ℝ := coefA2 P E side t b3 ξ (Bcoef P φm φp D E side ξ t p)
    (Mcoef P φm φp D E side ξ t) with hA2p
  set f1p : ℝ := coefF1 P E side t b3 ξ (Bcoef P φm φp D E side ξ t p) with hf1p
  set ep : ℝ := deriv (fun σ => outer φm φp side (P.x0 σ) σ) t with hep
  set L1 : ℝ := sc.Q1xi + sc.h with hL1
  set L2 : ℝ := sc.xi * sc.j + sc.z with hL2
  set Apoly : ℝ → ℝ := fun s => sc.A0 + s * A1p + s ^ 2 * A2p with hApoly
  set Vpoly : ℝ → ℝ := fun s => sc.Phi + s * L1 + s ^ 2 * L2 with hVpoly
  set V : ℝ → ℝ := fun s => centerBase P φm φp E D side s ξ t p with hV
  set Vξ : ℝ → ℝ := fun s =>
    derivWithin (fun z => centerBase P φm φp E D side s z t p) (layerDomain side) ξ with hVξ
  set Vξξ : ℝ → ℝ := fun s =>
    derivWithin (fun z => derivWithin (fun y => centerBase P φm φp E D side s y t p)
      (layerDomain side) z) (layerDomain side) ξ with hVξξ
  set Vt : ℝ → ℝ := fun s => deriv (fun σ => centerBase P φm φp E D side s ξ σ p) t with hVt
  set Vp : ℝ → ℝ := fun s => deriv (fun σ => centerBase P φm φp E D side s ξ t σ) p with hVp
  set As : ℝ → ℝ := fun s => asl P side t ((V s, P.x0 t + s * ξ), s) with hAs
  set fs : ℝ → ℝ := fun s => fsl P side t ((V s, P.x0 t + s * ξ), s) with hfs

  have hscj : sc.j = sideDx2 P side (outer φm φp side) t (P.x0 t) := by
    simp only [hsc, q2Scalars]
  have hVξξT : Tendsto (fun s : ℝ => (Vξξ s
      - (familyXiXi (layerDomain side) (D.Q0 side) ξ t p
        + s * familyXiXi (layerDomain side) (D.Q1 side) ξ t p + s ^ 2 * sc.j)) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := centerBase_xixi_limit (P := P) (side := side) (D := D) (ξ := ξ) (t := t) (p := p)
      (r := r) i hO hQ0c hQ1c hS2 hξ hp
    rw [hscj]
    have h' : Tendsto (fun s : ℝ => (familyXiXi (layerDomain side) (centerBase P φm φp E D side s)
        ξ t p - familyXiXi (layerDomain side) (D.Q0 side) ξ t p
        - s * familyXiXi (layerDomain side) (D.Q1 side) ξ t p) / s ^ 2
        - sideDx2 P side (outer φm φp side) t (P.x0 t))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h2 := h.sub_const (sideDx2 P side (outer φm φp side) t (P.x0 t))
      simpa using h2
    refine h'.congr' ?_
    filter_upwards [eventually_ne_zero_gt] with s hs
    simp only [hVξξ, familyXiXi, familyXi]
    field_simp
    ring
  have hVξT : Tendsto (fun s : ℝ => (Vξ s - Vpoly s) / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := centerBase_xi_second (P := P) (side := side) (D := D) (ξ := ξ) (t := t) (p := p)
      (r := r) i hO hQ0c hQ1c hξ hp
    refine h.congr' ?_
    filter_upwards [] with s
    simp only [hVξ, hVpoly, hL1, hL2, hsc, q2Scalars, Q2Scalars.h, Q2Scalars.j,
      Q2Scalars.z, familyXi]
  have hVξlim : Tendsto Vξ (𝓝[>] (0 : ℝ)) (𝓝 sc.Phi) := by
    have hpoly : Tendsto Vpoly (𝓝[>] (0 : ℝ)) (𝓝 sc.Phi) := by
      have h1 : Tendsto (fun s : ℝ => s * L1) (𝓝[>] (0 : ℝ)) (𝓝 (0 * L1)) :=
        hid.mul_const L1
      have h2 : Tendsto (fun s : ℝ => s ^ 2 * L2) (𝓝[>] (0 : ℝ)) (𝓝 (0 ^ 2 * L2)) :=
        (hid.pow 2).mul_const L2
      have h3 : Tendsto (fun s : ℝ => sc.Phi + s * L1 + s ^ 2 * L2) (𝓝[>] (0 : ℝ))
          (𝓝 (sc.Phi + 0 * L1 + 0 ^ 2 * L2)) :=
        (tendsto_const_nhds.add h1).add h2
      simpa [hVpoly] using h3
    have hd : Tendsto (fun s : ℝ => (Vξ s - Vpoly s) + Vpoly s) (𝓝[>] (0 : ℝ))
        (𝓝 (0 + sc.Phi)) := by
      have h0 : Tendsto (fun s : ℝ => (Vξ s - Vpoly s)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h1 : Tendsto (fun s : ℝ => s ^ 2 * ((Vξ s - Vpoly s) / s ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have h2 := (hid.pow 2).mul hVξT
          simpa using h2
        refine h1.congr' ?_
        filter_upwards [eventually_ne_zero_gt] with s hs
        field_simp
      exact h0.add hpoly
    have hd' : Tendsto (fun s : ℝ => (Vξ s - Vpoly s) + Vpoly s) (𝓝[>] (0 : ℝ)) (𝓝 sc.Phi) := by
      simpa using hd
    refine hd'.congr' ?_
    filter_upwards [] with s
    ring
  have hu0 : outer φm φp side (P.x0 t) t + D.Q0 side ξ t p ∈ Ioo P.stateLo P.stateHi := by
    rw [hQ0]
    exact Q0cand_amp_mem (P := P) (i := i) htube.1 htube.2 hξ
  have hAT : Tendsto (fun s : ℝ => (As s - Apoly s) / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := A_curve_expansion (P := P) (side := side) (D := D) (ξ := ξ) (t := t) (p := p)
      i hO hξ hu0
    have h' : Tendsto (fun s : ℝ => (As s - (sc.A0 + s * A1p + s ^ 2 * A2p)) / s ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine h.congr' ?_
      filter_upwards [eventually_ne_zero_gt] with s hs
      simp only [hAs, hV, hb3, hA1p, hA2p, hsc, q2Scalars, q2Scalars_A1, q2Scalars_A2,
        Q2Scalars.A1, Q2Scalars.A2, coefA1, coefA2, dirc, boxT, asl, base3, Bcoef, Mcoef]
    refine h'.congr' ?_
    filter_upwards [] with s
    rw [hApoly]
  have hfT : Tendsto (fun s : ℝ => (fs s - (sc.f0 + s * f1p)) / s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := f_curve_expansion (P := P) (side := side) (D := D) (ξ := ξ) (t := t) (p := p)
      i hO hξ hu0
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [hfs, hV, hb3, hf1p, hsc, q2Scalars, q2Scalars_f1, Q2Scalars.f1,
      coefF1, fdirc, boxT, fsl, base3, Bcoef]
  have hVtT : Tendsto Vt (𝓝[>] (0 : ℝ)) (𝓝 (ep + familyT (D.Q0 side) ξ t p)) := by
    have hcont : Continuous fun τ : ℝ => |p - p₀ τ| :=
      (continuous_const.sub (hp0c.comp continuous_id)).abs
    have hball : ∀ᶠ τ : ℝ in 𝓝 t, |p - p₀ τ| < r :=
      hcont.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hp)
    have hQ0ev : ∀ᶠ τ in 𝓝 t, D.Q0 side 0 τ p = p - outer φm φp side (P.x0 τ) τ := by
      filter_upwards [hball] with τ hτ
      exact hQ0law τ hτ
    have hQ1ev : ∀ᶠ τ in 𝓝 t, D.Q1 side 0 τ p = -regular1 P φm φp E side (P.x0 τ) τ := by
      filter_upwards [hball] with τ hτ
      exact hQ1law τ hτ
    have h := centerBase_t_limit (P := P) (φm := φm) (φp := φp) (E := E) (side := side)
      (D := D) (t := t) (p := p) i hO hQ0t hQ1t hQ0ev hQ1ev hOeq hξ
    simpa [hVt, hep] using h
  have hVpT : ∀ s : ℝ, Vp s = familyP (D.Q0 side) ξ t p + s * familyP (D.Q1 side) ξ t p := by
    intro s
    have h := centerBase_p (P := P) (φm := φm) (φp := φp) (E := E) (side := side) (D := D)
      (s := s) (ξ := ξ) (t := t) (p := p)
      (hQ0p ξ hξ) (hQ1p ξ hξ)
    simpa [hVp] using h

  have hs0 : familyXiXi (layerDomain side) (D.Q0 side) ξ t p - sc.A0 * sc.Phi = 0 := by
    have h := s0_cancellation (P := P) (i := i) (side := side) (D := D) (ξ := ξ) (t := t) (p := p)
      (hQ0 side) hξ htube
    simpa [hsc, q2Scalars, Q2Scalars.A0, Q2Scalars.Phi, asl, base3] using h
  have hs1 : familyXiXi (layerDomain side) (D.Q1 side) ξ t p - sc.A0 * sc.Q1xi
      - sc.Au0 * sc.Phi * sc.Q1
      = (sc.Au0 * (sc.xi * sc.h + sc.w) + sc.xi * sc.Ax0 + sc.Ae0 - sc.c) * sc.Phi
        + sc.A0 * sc.h + sc.f0 := by
    have hp' : |p - p₀ t| < min r (min (q / 2) (q' / 2)) := by
      rw [min_eq_left hrr]; exact hp
    have h := s1_bridge (P := P) (i := i) (side := side) (D := D) (q := q) (q' := q')
      (r := r) (ξ := ξ) (t := t) (p := p) hq hq' hg ht hQ0 hQ1 hξ hp'

    have hXJ : P.x0 t ∈ sideInterval P side t :=
      x0_mem_sideInterval (P := P) (side := side) (t := t) (hgeo.interface_inside t)
    have hu0Icc : outer φm φp side (P.x0 t) t + D.Q0 side ξ t p ∈ Icc P.stateLo P.stateHi :=
      Ioo_subset_Icc_self hu0
    have hAu : derivWithin (fun z => sideA P side z (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
          (outer φm φp side (P.x0 t) t + D.Q0 side ξ t p) = sc.Au0 := by
      rw [hsc]; simp only [q2Scalars, Q2Scalars.Au0]
      rw [← hb3]
      exact (dirc_u_eq (P := P) (i := i) (side := side) (t := t) hu0Icc hXJ).symm
    have hAx : derivWithin (fun z => sideA P side
          (outer φm φp side (P.x0 t) t + D.Q0 side ξ t p) z t 0)
          (sideInterval P side t) (P.x0 t) = sc.Ax0 := by
      rw [hsc]; simp only [q2Scalars, Q2Scalars.Ax0]
      rw [← hb3]
      exact (dirc_x_eq (P := P) (i := i) (side := side) (t := t) hu0Icc hXJ).symm
    have hAe : derivWithin (fun z => sideA P side
          (outer φm φp side (P.x0 t) t + D.Q0 side ξ t p) (P.x0 t) t z) (Icc 0 E) 0 = sc.Ae0 := by
      rw [hsc]; simp only [q2Scalars, Q2Scalars.Ae0]
      rw [← hb3]
      exact (dirc_e_eq (P := P) (i := i) (side := side) (t := t) hu0Icc hXJ).symm
    have hA0 : sideA P side (outer φm φp side (P.x0 t) t + D.Q0 side ξ t p) (P.x0 t) t 0
        = sc.A0 := by
      rw [hsc]; simp only [q2Scalars, Q2Scalars.A0, asl, base3]
    have hf0 : sideF P side (outer φm φp side (P.x0 t) t + D.Q0 side ξ t p) (P.x0 t) t 0
        = sc.f0 := by
      rw [hsc]; simp only [q2Scalars, Q2Scalars.f0, fsl, base3]
    rw [hAu, hAx, hAe, hA0, hf0] at h
    have hLHS : layerLinearOp P φm φp D side (D.Q1 side) ξ t p
        = familyXiXi (layerDomain side) (D.Q1 side) ξ t p - sc.A0 * sc.Q1xi
          - sc.Au0 * sc.Phi * sc.Q1 := by
      rw [hQ1]
      rw [show layerLinearOp P φm φp D side (Q1cand P φm φp q q' E side) ξ t p
          = familyXiXi (layerDomain side) (Q1cand P φm φp q q' E side) ξ t p
            - sideA P side (outer φm φp side (P.x0 t) t + D.Q0 side ξ t p)
                (P.x0 t) t 0 * familyXi (layerDomain side) (Q1cand P φm φp q q' E side) ξ t p
            - derivWithin (fun z => sideA P side z (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
                (outer φm φp side (P.x0 t) t + D.Q0 side ξ t p)
              * familyXi (layerDomain side) (D.Q0 side) ξ t p
              * Q1cand P φm φp q q' E side ξ t p from rfl]
      rw [hAu, hA0]
      rw [show familyXi (layerDomain side) (D.Q0 side) ξ t p = sc.Phi from by
        rw [hsc]; simp only [q2Scalars, Q2Scalars.Phi]]
      rw [show Q1cand P φm φp q q' E side ξ t p = sc.Q1 from by
        rw [← hQ1, hsc]; simp only [q2Scalars, Q2Scalars.Q1]]
      rw [show familyXi (layerDomain side) (Q1cand P φm φp q q' E side) ξ t p = sc.Q1xi from by
        rw [← hQ1, hsc]; simp only [q2Scalars, Q2Scalars.Q1xi]]
    rw [hLHS] at h
    exact h

  set D1 : ℝ → ℝ := fun s => Vξξ s - (familyXiXi (layerDomain side) (D.Q0 side) ξ t p
      + s * familyXiXi (layerDomain side) (D.Q1 side) ξ t p + s ^ 2 * sc.j) with hD1
  set D2 : ℝ → ℝ := fun s => As s * Vξ s - Apoly s * Vpoly s with hD2
  set D3 : ℝ → ℝ := fun s => s * deriv P.x0 t * (Vξ s - Vpoly s) with hD3
  set D4 : ℝ → ℝ := fun s => -(s ^ 2 * (Vt s + deriv p₀ t * Vp s
      - (ep + familyT (D.Q0 side) ξ t p + deriv p₀ t * familyP (D.Q0 side) ξ t p))) with hD4
  set D5 : ℝ → ℝ := fun s => -(s * fs s - (s * sc.f0 + s ^ 2 * f1p)) with hD5
  set D6 : ℝ → ℝ := fun s => (familyXiXi (layerDomain side) (D.Q0 side) ξ t p
      + s * familyXiXi (layerDomain side) (D.Q1 side) ξ t p + s ^ 2 * sc.j)
      - Apoly s * Vpoly s + s * deriv P.x0 t * Vpoly s
      - s ^ 2 * (ep + familyT (D.Q0 side) ξ t p + deriv p₀ t * familyP (D.Q0 side) ξ t p)
      - (s * sc.f0 + s ^ 2 * f1p) - sc.C2 * s ^ 2 with hD6
  have hD1T : Tendsto (fun s : ℝ => D1 s / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := hVξξT
  have hApolyT : Tendsto Apoly (𝓝[>] (0 : ℝ)) (𝓝 sc.A0) := by
    have h1 : Tendsto (fun s : ℝ => s * A1p) (𝓝[>] (0 : ℝ)) (𝓝 (0 * A1p)) := hid.mul_const A1p
    have h2 : Tendsto (fun s : ℝ => s ^ 2 * A2p) (𝓝[>] (0 : ℝ)) (𝓝 (0 ^ 2 * A2p)) :=
      (hid.pow 2).mul_const A2p
    have h3 : Tendsto (fun s : ℝ => sc.A0 + s * A1p + s ^ 2 * A2p) (𝓝[>] (0 : ℝ))
        (𝓝 (sc.A0 + 0 * A1p + 0 ^ 2 * A2p)) := (tendsto_const_nhds.add h1).add h2
    simpa [hApoly] using h3
  have hD2T : Tendsto (fun s : ℝ => D2 s / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h2a : Tendsto (fun s : ℝ => (As s - Apoly s) * Vξ s / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      div_sq_mul' hAT hVξlim
    have h2b : Tendsto (fun s : ℝ => Apoly s * ((Vξ s - Vpoly s) / s ^ 2))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := hApolyT.mul hVξT
      simpa using h
    have hsum : Tendsto (fun s : ℝ => (As s - Apoly s) * Vξ s / s ^ 2
        + Apoly s * ((Vξ s - Vpoly s) / s ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := h2a.add h2b
      simpa using h
    refine hsum.congr' ?_
    filter_upwards [eventually_ne_zero_gt] with s hs
    simp only [hD2]
    field_simp
    ring
  have hD3T : Tendsto (fun s : ℝ => D3 s / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hdiv : Tendsto (fun s : ℝ => (Vξ s - Vpoly s) / s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      div_of_div_sq hVξT
    have h' : Tendsto (fun s : ℝ => deriv P.x0 t * ((Vξ s - Vpoly s) / s))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := hdiv.const_mul (deriv P.x0 t)
      simpa using h
    refine h'.congr' ?_
    filter_upwards [eventually_ne_zero_gt] with s hs
    simp only [hD3]
    field_simp
  have hD4T : Tendsto (fun s : ℝ => D4 s / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hVp_tend : Tendsto Vp (𝓝[>] (0 : ℝ)) (𝓝 (familyP (D.Q0 side) ξ t p)) := by
      have hfun : (fun s : ℝ => familyP (D.Q0 side) ξ t p + s * familyP (D.Q1 side) ξ t p)
          = Vp := by funext s; exact (hVpT s).symm
      rw [← hfun]
      have h2 : Tendsto (fun s : ℝ => familyP (D.Q0 side) ξ t p
          + s * familyP (D.Q1 side) ξ t p) (𝓝[>] (0 : ℝ))
          (𝓝 (familyP (D.Q0 side) ξ t p + 0 * familyP (D.Q1 side) ξ t p)) :=
        tendsto_const_nhds.add (hid.mul_const _)
      simpa using h2
    have h1 : Tendsto (fun s : ℝ => Vt s + deriv p₀ t * Vp s) (𝓝[>] (0 : ℝ))
        (𝓝 ((ep + familyT (D.Q0 side) ξ t p)
          + deriv p₀ t * familyP (D.Q0 side) ξ t p)) :=
      hVtT.add (hVp_tend.const_mul (deriv p₀ t))
    have hX : Tendsto (fun s : ℝ => Vt s + deriv p₀ t * Vp s
        - (ep + familyT (D.Q0 side) ξ t p + deriv p₀ t * familyP (D.Q0 side) ξ t p))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := h1.sub_const (ep + familyT (D.Q0 side) ξ t p
        + deriv p₀ t * familyP (D.Q0 side) ξ t p)
      simpa using h
    have h' : Tendsto (fun s : ℝ => -(Vt s + deriv p₀ t * Vp s
        - (ep + familyT (D.Q0 side) ξ t p + deriv p₀ t * familyP (D.Q0 side) ξ t p)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := hX.neg
      simpa using h
    refine h'.congr' ?_
    filter_upwards [eventually_ne_zero_gt] with s hs
    simp only [hD4]
    field_simp
  have hD5T : Tendsto (fun s : ℝ => D5 s / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h' : Tendsto (fun s : ℝ => -((fs s - (sc.f0 + s * f1p)) / s))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := hfT.neg
      simpa using h
    refine h'.congr' ?_
    filter_upwards [eventually_ne_zero_gt] with s hs
    simp only [hD5]
    field_simp

  have hD6poly : ∀ s : ℝ, D6 s
      = s ^ 3 * (-(sc.A1 * L2 + sc.A2 * L1) + deriv P.x0 t * L2) + s ^ 4 * (-(sc.A2 * L2)) := by
    intro s
    rw [hD6]
    rw [show familyXiXi (layerDomain side) (D.Q0 side) ξ t p = sc.A0 * sc.Phi from by
          linarith [hs0],
      show familyXiXi (layerDomain side) (D.Q1 side) ξ t p
          = sc.A0 * sc.Q1xi + sc.Au0 * sc.Phi * sc.Q1
            + ((sc.Au0 * (sc.xi * sc.h + sc.w) + sc.xi * sc.Ax0 + sc.Ae0 - sc.c) * sc.Phi
              + sc.A0 * sc.h + sc.f0) from by linarith [hs1]]
    simp only [hApoly, hVpoly, hL1, hL2, hsc, hep, q2Scalars, q2Scalars_A1, q2Scalars_A2,
      q2Scalars_f1, Q2Scalars.C2, Q2Scalars.A1, Q2Scalars.A2, Q2Scalars.f1, Q2Scalars.L,
      Q2Scalars.B, Q2Scalars.M, Q2Scalars.tau, hA1p, hA2p, hf1p, hb3,
      coefA1, coefA2, coefF1, dirc, boxT, asl, fsl, base3, Bcoef, Mcoef, sideDx]
    ring
  have hD6T : Tendsto (fun s : ℝ => D6 s / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hlim : Tendsto (fun s : ℝ => s * (-(sc.A1 * L2 + sc.A2 * L1) + deriv P.x0 t * L2)
        + s ^ 2 * (-(sc.A2 * L2))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun s : ℝ => s * (-(sc.A1 * L2 + sc.A2 * L1) + deriv P.x0 t * L2))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using hid.mul_const (-(sc.A1 * L2 + sc.A2 * L1) + deriv P.x0 t * L2)
      have h2 : Tendsto (fun s : ℝ => s ^ 2 * (-(sc.A2 * L2))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using (hid.pow 2).mul_const (-(sc.A2 * L2))
      have h := h1.add h2
      simpa using h
    refine hlim.congr' ?_
    filter_upwards [eventually_ne_zero_gt] with s hs
    rw [hD6poly s]
    field_simp

  have hcomb : Tendsto (fun s : ℝ => (((((D1 s + D3 s) + D4 s) + D5 s) + D6 s) - D2 s) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h13 := div_sq_add hD1T hD3T
    have h134 := div_sq_add h13 hD4T
    have h1345 := div_sq_add h134 hD5T
    have h13456 := div_sq_add h1345 hD6T
    have hAll := div_sq_sub h13456 hD2T
    refine hAll.congr' ?_
    filter_upwards [] with s
    ring_nf
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hsne : s ≠ 0 := ne_of_gt hs
  simp only [hD1, hD2, hD3, hD4, hD5, hD6, hAs, hfs, hV, hVξ, hVξξ, hVt, hVp, hApoly,
    hVpoly, hL1, hL2, hep, hsc, scaledOp, asl, fsl]
  field_simp
  ring
set_option maxHeartbeats 2000000 in
theorem Q2_source_limit {side : Side} {D : Pieces} {q q' r : ℝ} {ξ t p : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hO : ContDiffOn ℝ 1 (Function.uncurry (D.outer2 side)) (sideDomain P side))
    (hQ0 : ∀ s, D.Q0 s = Q0cand P φm φp s)
    (hQ1 : D.Q1 side = Q1cand P φm φp q q' E side)
    (hQ0c : FamilyClass (layerDomain side) p₀ r (D.Q0 side))
    (hQ1c : FamilyClass (layerDomain side) p₀ r (D.Q1 side))
    (hS2 : ContDiffOn ℝ 1 (sideDx P side (D.outer2 side) t) (sideInterval P side t))
    (hQ0t : ∀ x : ℝ, x ∈ layerDomain side →
      HasDerivAt (fun σ => D.Q0 side x σ p) (familyT (D.Q0 side) x t p) t)
    (hQ1t : ∀ x : ℝ, x ∈ layerDomain side →
      HasDerivAt (fun σ => D.Q1 side x σ p) (familyT (D.Q1 side) x t p) t)
    (hQ0p : ∀ x : ℝ, x ∈ layerDomain side →
      HasDerivAt (fun σ => D.Q0 side x t σ) (familyP (D.Q0 side) x t p) p)
    (hQ1p : ∀ x : ℝ, x ∈ layerDomain side →
      HasDerivAt (fun σ => D.Q1 side x t σ) (familyP (D.Q1 side) x t p) p)
    (hp0c : Continuous p₀)
    (hQ0law : ∀ τ : ℝ, |p - p₀ τ| < r → D.Q0 side 0 τ p = p - outer φm φp side (P.x0 τ) τ)
    (hQ1law : ∀ τ : ℝ, |p - p₀ τ| < r → D.Q1 side 0 τ p = -regular1 P φm φp E side (P.x0 τ) τ)
    (hOeq : D.outer2 side = outer2Frozen P φm φp E side)
    (hq : 0 < q) (hq' : 0 < q')
    (hg : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t)
    (ht : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t)
    (hrr : r ≤ min (q / 2) (q' / 2))
    (hξ : ξ ∈ layerDomain side) (hp : |p - p₀ t| < r) :
    Tendsto (fun s : ℝ => scaledOp P side p₀ (centerBase P φm φp E D side) s ξ t p / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (-q2Source P φm φp p₀ E D side ξ t p)) := by
  have hpeano := scaledOp_peano (P := P) (side := side) (D := D) (q := q) (q' := q') (r := r)
    (ξ := ξ) (t := t) (p := p) i hO hQ0 hQ1 hQ0c hQ1c hS2 hQ0t hQ1t hQ0p hQ1p hp0c hQ0law hQ1law
    hOeq hq hq' hg ht hrr hξ hp
  set C₂ : ℝ := (q2Scalars (p₀ := p₀) P φm φp D E side ξ t p).C2 with hC₂
  have hcoeff : coeff 2 (fun s : ℝ => scaledOp P side p₀ (centerBase P φm φp E D side) s ξ t p)
      = C₂ := coeff_eq_of_peano hpeano
  have hsrc : q2Source P φm φp p₀ E D side ξ t p = -C₂ := by
    simp only [q2Source, hcoeff]
  rw [hsrc, neg_neg]

  have hne : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ≠ 0 := eventually_ne_zero_gt
  have hlim : Tendsto (fun s : ℝ => (scaledOp P side p₀ (centerBase P φm φp E D side) s ξ t p
        - C₂ * s ^ 2) / s ^ 2 + C₂) (𝓝[>] (0 : ℝ)) (𝓝 (0 + C₂)) :=
    hpeano.add_const C₂
  have hlim' : Tendsto (fun s : ℝ => (scaledOp P side p₀ (centerBase P φm φp E D side) s ξ t p
        - C₂ * s ^ 2) / s ^ 2 + C₂) (𝓝[>] (0 : ℝ)) (𝓝 C₂) := by
    simpa using hlim
  refine hlim'.congr' ?_
  filter_upwards [hne] with s hs
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  field_simp
  ring
end Rev128SecondOrderBarrier
