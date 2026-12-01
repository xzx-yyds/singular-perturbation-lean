import SingularPerturbation.SecondOrder.Rev128SecQ2DirBound

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.SideJets
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {side : Side}
noncomputable def trace4 (P : EquationData) (φm φp : Field) (side : Side) (t : ℝ) :
    (ℝ × ℝ × ℝ) × ℝ :=
  traceBoxCurve P (outer φm φp side) t
theorem trace4_mem_coefBox (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ) :
    trace4 P φm φp side t ∈ coefBox P E side :=
  traceBoxCurve_mem_coefBox (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i t
private theorem base4_eq_uMove {D : Pieces} (z : ℝ × (ℝ × ℝ)) :
    base4 P φm φp D side z
      = uMove (trace4 P φm φp side z.2.1) (D.Q0 side z.1 z.2.1 z.2.2) := rfl
private theorem uMove_convex_mem {Q : (ℝ × ℝ × ℝ) × ℝ} {d : ℝ}
    (h0 : Q ∈ coefBox P E side) (h1 : uMove Q d ∈ coefBox P E side) :
    ∀ s ∈ Icc (0 : ℝ) 1, uMove Q (s * d) ∈ coefBox P E side := by
  obtain ⟨⟨u, x, t⟩, e⟩ := Q
  obtain ⟨⟨hu0, hx⟩, he⟩ := h0
  obtain ⟨⟨hu1, -⟩, -⟩ := h1
  simp only [uMove] at hu1
  intro s hs
  simp only [uMove]
  have hlo : P.stateLo ≤ u + s * d := by nlinarith [hs.1, hs.2, hu0.1, hu1.1]
  have hhi : u + s * d ≤ P.stateHi := by nlinarith [hs.1, hs.2, hu0.2, hu1.2]
  exact ⟨⟨⟨hlo, hhi⟩, hx⟩, he⟩
theorem abs_atom_diff_le {Ψ : ((ℝ × ℝ × ℝ) × ℝ) → ℝ} {M : ℝ} {D : Pieces}
    {z : ℝ × (ℝ × ℝ)}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hΨ : ContDiffOn ℝ 1 Ψ (coefBox P E side))
    (hM : ∀ Q ∈ coefBox P E side, ‖fderivWithin ℝ Ψ (coefBox P E side) Q‖ ≤ M)
    (hbase : base4 P φm φp D side z ∈ coefBox P E side) :
    |Ψ (base4 P φm φp D side z) - Ψ (trace4 P φm φp side z.2.1)|
      ≤ M * |D.Q0 side z.1 z.2.1 z.2.2| := by
  rw [base4_eq_uMove (P := P) (φm := φm) (φp := φp) (side := side) (D := D) z]
  refine abs_u_sub_le (P := P) (E := E) (side := side) (Ψ := Ψ) (M := M) hM hΨ ?_
  intro s hs
  exact uMove_convex_mem (P := P) (E := E) (side := side) (Q := trace4 P φm φp side z.2.1)
    (trace4_mem_coefBox (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i
      z.2.1) hbase s hs
private def uVec (d : ℝ) : (ℝ × ℝ × ℝ) × ℝ := ((d, 0, 0), 0)
private theorem norm_uVec (d : ℝ) : ‖uVec d‖ = |d| := norm_uMoveDir d
private theorem norm4_le (a b c e : ℝ) :
    ‖(((a, (b, c)), e) : (ℝ × ℝ × ℝ) × ℝ)‖ ≤ |a| + |b| + |c| + |e| := by
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  have hc := abs_nonneg c
  have hd := abs_nonneg e
  simp only [Prod.norm_def, Real.norm_eq_abs]
  exact max_le (max_le (by linarith) (max_le (by linarith) (by linarith))) (by linarith)
noncomputable def trace4T (P : EquationData) (φm φp : Field) (side : Side) (t : ℝ) :
    (ℝ × ℝ × ℝ) × ℝ :=
  ((deriv (fun σ => outer φm φp side (P.x0 σ) σ) t, (deriv P.x0 t, 1)), 0)
noncomputable def base4T (P : EquationData) (φm φp : Field) (D : Pieces) (side : Side)
    (z : ℝ × (ℝ × ℝ)) : (ℝ × ℝ × ℝ) × ℝ :=
  ((deriv (fun σ => outer φm φp side (P.x0 σ) σ) z.2.1
      + familyT (D.Q0 side) z.1 z.2.1 z.2.2, (deriv P.x0 z.2.1, 1)), 0)
noncomputable def base4P (_P : EquationData) (_φm _φp : Field) (D : Pieces) (side : Side)
    (z : ℝ × (ℝ × ℝ)) : (ℝ × ℝ × ℝ) × ℝ :=
  ((familyP (D.Q0 side) z.1 z.2.1 z.2.2, (0, 0)), 0)
private theorem base4T_eq {D : Pieces} (z : ℝ × (ℝ × ℝ)) :
    base4T P φm φp D side z
      = trace4T P φm φp side z.2.1 + uVec (familyT (D.Q0 side) z.1 z.2.1 z.2.2) := by
  simp only [base4T, trace4T, uVec, Prod.mk_add_mk, add_zero]
private theorem base4P_eq {D : Pieces} (z : ℝ × (ℝ × ℝ)) :
    base4P P φm φp D side z = uVec (familyP (D.Q0 side) z.1 z.2.1 z.2.2) := by
  simp only [base4P, uVec]
theorem norm_trace4T_le (_i : SecondBarrierInputsSimple P φm φp p₀ E) {B X : ℝ}
    (hB : ∀ t : ℝ, |deriv (fun σ => outer φm φp side (P.x0 σ) σ) t| ≤ B)
    (hX : ∀ t : ℝ, |deriv P.x0 t| ≤ X) (t : ℝ) :
    ‖trace4T P φm φp side t‖ ≤ B + X + 1 := by
  have h := norm4_le (deriv (fun σ => outer φm φp side (P.x0 σ) σ) t) (deriv P.x0 t) 1 0
  rw [abs_one, abs_zero] at h
  simp only [trace4T]
  linarith [h, hB t, hX t]
theorem norm_base4T_le (_i : SecondBarrierInputsSimple P φm φp p₀ E) {B X : ℝ} {D : Pieces}
    (hB : ∀ t : ℝ, |deriv (fun σ => outer φm φp side (P.x0 σ) σ) t| ≤ B)
    (hX : ∀ t : ℝ, |deriv P.x0 t| ≤ X) (z : ℝ × (ℝ × ℝ)) :
    ‖base4T P φm φp D side z‖ ≤ B + X + 1 + |familyT (D.Q0 side) z.1 z.2.1 z.2.2| := by
  have h := norm4_le (deriv (fun σ => outer φm φp side (P.x0 σ) σ) z.2.1
      + familyT (D.Q0 side) z.1 z.2.1 z.2.2) (deriv P.x0 z.2.1) 1 0
  rw [abs_one, abs_zero] at h
  simp only [base4T]
  linarith [h, hB z.2.1, hX z.2.1, abs_add_le (deriv (fun σ => outer φm φp side (P.x0 σ) σ) z.2.1)
    (familyT (D.Q0 side) z.1 z.2.1 z.2.2)]
theorem norm_base4P_le {D : Pieces} (z : ℝ × (ℝ × ℝ)) :
    ‖base4P P φm φp D side z‖ = |familyP (D.Q0 side) z.1 z.2.1 z.2.2| := by
  rw [base4P_eq, norm_uVec]
theorem trace4_t_hasDerivAt (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => trace4 P φm φp side s) (trace4T P φm φp side t) t := by
  have hO : HasDerivAt (fun σ : ℝ => outer φm φp side (P.x0 σ) σ)
      (deriv (fun σ => outer φm φp side (P.x0 σ) σ) t) t :=
    ((outer_trace_contDiff (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i side).differentiable
      (by norm_num)).differentiableAt.hasDerivAt
  have hx0 : HasDerivAt P.x0 (deriv P.x0 t) t :=
    (i.toInputs.hx.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have h1 : HasDerivAt (fun s : ℝ => (outer φm φp side (P.x0 s) s, (P.x0 s, s)))
      ((deriv (fun σ => outer φm φp side (P.x0 σ) σ) t, (deriv P.x0 t, 1))) t :=
    hO.prodMk (hx0.prodMk (hasDerivAt_id t))
  exact h1.prodMk (hasDerivAt_const t (0 : ℝ))
theorem base4_eventually_mem_t (i : SecondBarrierInputsSimple P φm φp p₀ E) {D : Pieces} {r : ℝ}
    (hQ0 : ∀ s, D.Q0 s = Q0cand P φm φp s)
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t)
    {x t p : ℝ} (hx : x ∈ layerDomain side) (hp : |p - p₀ t| < r) (hp0 : Continuous p₀) :
    ∀ᶠ s : ℝ in 𝓝 t, base4 P φm φp D side (x, (s, p)) ∈ coefBox P E side := by
  have hcont : Continuous fun s : ℝ => |p - p₀ s| := (continuous_const.sub (hp0.comp continuous_id)).abs
  have hev : ∀ᶠ s : ℝ in 𝓝 t, |p - p₀ s| < r :=
    hcont.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hp)
  filter_upwards [hev] with s hs
  exact base4_mem (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (D := D)
    (r := r) i hQ0 hx hs htube
theorem atom_t_hasDerivAt {x t p : ℝ} {Ψ : ((ℝ × ℝ × ℝ) × ℝ) → ℝ} {D : Pieces}
    (hΨ : ContDiffOn ℝ 1 Ψ (coefBox P E side))
    (hbase : base4 P φm φp D side (x, (t, p)) ∈ coefBox P E side)
    (hpath : HasDerivAt (fun s : ℝ => base4 P φm φp D side (x, (s, p)))
      (base4T P φm φp D side (x, (t, p))) t)
    (hev : ∀ᶠ s : ℝ in 𝓝 t, base4 P φm φp D side (x, (s, p)) ∈ coefBox P E side) :
    HasDerivAt (fun s : ℝ => Ψ (base4 P φm φp D side (x, (s, p))))
      (fderivWithin ℝ Ψ (coefBox P E side) (base4 P φm φp D side (x, (t, p)))
        (base4T P φm φp D side (x, (t, p)))) t := by
  have hwithin : HasFDerivWithinAt Ψ
      (fderivWithin ℝ Ψ (coefBox P E side) (base4 P φm φp D side (x, (t, p))))
      (coefBox P E side) (base4 P φm φp D side (x, (t, p))) :=
    (hΨ.differentiableOn one_ne_zero _ hbase).hasFDerivWithinAt
  exact hwithin.comp_hasDerivAt t hpath hev
theorem atom_p_hasDerivAt {x t p : ℝ} {Ψ : ((ℝ × ℝ × ℝ) × ℝ) → ℝ} {D : Pieces}
    (hΨ : ContDiffOn ℝ 1 Ψ (coefBox P E side))
    (hbase : base4 P φm φp D side (x, (t, p)) ∈ coefBox P E side)
    (hpath : HasDerivAt (fun s : ℝ => base4 P φm φp D side (x, (t, s)))
      (base4P P φm φp D side (x, (t, p))) p)
    (hev : ∀ᶠ s : ℝ in 𝓝 p, base4 P φm φp D side (x, (t, s)) ∈ coefBox P E side) :
    HasDerivAt (fun s : ℝ => Ψ (base4 P φm φp D side (x, (t, s))))
      (fderivWithin ℝ Ψ (coefBox P E side) (base4 P φm φp D side (x, (t, p)))
        (base4P P φm φp D side (x, (t, p)))) p := by
  have hwithin : HasFDerivWithinAt Ψ
      (fderivWithin ℝ Ψ (coefBox P E side) (base4 P φm φp D side (x, (t, p))))
      (coefBox P E side) (base4 P φm φp D side (x, (t, p))) :=
    (hΨ.differentiableOn one_ne_zero _ hbase).hasFDerivWithinAt
  exact hwithin.comp_hasDerivAt p hpath hev
theorem base4_eventually_mem_p (i : SecondBarrierInputsSimple P φm φp p₀ E) {D : Pieces} {r : ℝ}
    (hQ0 : ∀ s, D.Q0 s = Q0cand P φm φp s)
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t)
    {x t p : ℝ} (hx : x ∈ layerDomain side) (hp : |p - p₀ t| < r) :
    ∀ᶠ s : ℝ in 𝓝 p, base4 P φm φp D side (x, (t, s)) ∈ coefBox P E side := by
  have hcont : Continuous fun s : ℝ => |s - p₀ t| := (continuous_id.sub continuous_const).abs
  have hev : ∀ᶠ s : ℝ in 𝓝 p, |s - p₀ t| < r :=
    hcont.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hp)
  filter_upwards [hev] with s hs
  exact base4_mem (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (D := D)
    (r := r) i hQ0 hx hs htube
theorem abs_atom_diff_pd_le {Ψ : ((ℝ × ℝ × ℝ) × ℝ) → ℝ} {M : ℝ} {D : Pieces}
    {x t p : ℝ}
    (hM : ∀ Q ∈ coefBox P E side, ‖fderivWithin ℝ Ψ (coefBox P E side) Q‖ ≤ M)
    (hbase : base4 P φm φp D side (x, (t, p)) ∈ coefBox P E side) :
    |fderivWithin ℝ Ψ (coefBox P E side) (base4 P φm φp D side (x, (t, p)))
        (base4P P φm φp D side (x, (t, p)))|
      ≤ M * |familyP (D.Q0 side) x t p| := by
  rw [base4P_eq]
  refine (ContinuousLinearMap.le_opNorm
    (fderivWithin ℝ Ψ (coefBox P E side) (base4 P φm φp D side (x, (t, p)))) (uVec _)).trans ?_
  rw [norm_uVec]
  exact mul_le_mul_of_nonneg_right (hM _ hbase) (abs_nonneg _)
theorem abs_atom_diff_td_le {Ψ : ((ℝ × ℝ × ℝ) × ℝ) → ℝ} {M M₂ : ℝ} {D : Pieces} {E' : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hΨ : ContDiffOn ℝ 2 Ψ (coefBox P E side))
    (hM : ∀ Q ∈ coefBox P E side, ‖fderivWithin ℝ Ψ (coefBox P E side) Q‖ ≤ M)
    (hM₂ : ∀ Q ∈ coefBox P E side,
      ‖fderivWithin ℝ (fderivWithin ℝ Ψ (coefBox P E side)) (coefBox P E side) Q‖ ≤ M₂)
    {x t p : ℝ}
    (hbase : base4 P φm φp D side (x, (t, p)) ∈ coefBox P E side)
    (hW : ‖trace4T P φm φp side t‖ ≤ E') :
    |fderivWithin ℝ Ψ (coefBox P E side) (base4 P φm φp D side (x, (t, p)))
        (base4T P φm φp D side (x, (t, p)))
      - fderivWithin ℝ Ψ (coefBox P E side) (trace4 P φm φp side t)
        (trace4T P φm φp side t)|
      ≤ M₂ * E' * |D.Q0 side x t p| + M * |familyT (D.Q0 side) x t p| := by
  have huc := uniqueDiffOn_coefBox (P := P) (E := E) (side := side) i

  have hΦ : ContDiffOn ℝ 1 (fun Q => fderivWithin ℝ Ψ (coefBox P E side) Q (trace4T P φm φp side t))
      (coefBox P E side) := by
    have h1 : ContDiffOn ℝ 1 (fderivWithin ℝ Ψ (coefBox P E side)) (coefBox P E side) :=
      hΨ.fderivWithin huc (m := 1) (by norm_num)
    exact (h1.clm_apply contDiffOn_const)
  have hM' : ∀ Q ∈ coefBox P E side,
      ‖fderivWithin ℝ (fun Q => fderivWithin ℝ Ψ (coefBox P E side) Q (trace4T P φm φp side t))
        (coefBox P E side) Q‖ ≤ M₂ * E' := by
    intro Q hQ
    have hdiff : DifferentiableWithinAt ℝ (fderivWithin ℝ Ψ (coefBox P E side)) (coefBox P E side) Q :=
      (hΨ.fderivWithin huc (m := 1) (by norm_num)).differentiableOn one_ne_zero Q hQ
    refine (norm_fderivWithin_apply_le (K := coefBox P E side) hdiff (huc Q hQ)).trans ?_
    have hpos : (0 : ℝ) ≤ M₂ :=
      le_trans (norm_nonneg (fderivWithin ℝ (fderivWithin ℝ Ψ (coefBox P E side)) (coefBox P E side) Q))
        (hM₂ Q hQ)
    exact mul_le_mul (hM₂ Q hQ) hW (norm_nonneg (trace4T P φm φp side t)) hpos
  have hstep1 := abs_atom_diff_le (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    (side := side) (Ψ := fun Q => fderivWithin ℝ Ψ (coefBox P E side) Q (trace4T P φm φp side t))
    (M := M₂ * E') (D := D) (z := (x, (t, p))) i hΦ hM' hbase

  have hlin : fderivWithin ℝ Ψ (coefBox P E side) (base4 P φm φp D side (x, (t, p)))
        (base4T P φm φp D side (x, (t, p)))
      = fderivWithin ℝ Ψ (coefBox P E side) (base4 P φm φp D side (x, (t, p)))
          (trace4T P φm φp side t)
        + fderivWithin ℝ Ψ (coefBox P E side) (base4 P φm φp D side (x, (t, p)))
          (uVec (familyT (D.Q0 side) x t p)) := by
    rw [base4T_eq, map_add]
  have hsplit : |fderivWithin ℝ Ψ (coefBox P E side) (base4 P φm φp D side (x, (t, p)))
        (base4T P φm φp D side (x, (t, p)))
      - fderivWithin ℝ Ψ (coefBox P E side) (trace4 P φm φp side t)
        (trace4T P φm φp side t)|
      ≤ |fderivWithin ℝ Ψ (coefBox P E side) (base4 P φm φp D side (x, (t, p)))
          (trace4T P φm φp side t)
        - fderivWithin ℝ Ψ (coefBox P E side) (trace4 P φm φp side t)
          (trace4T P φm φp side t)|
        + |fderivWithin ℝ Ψ (coefBox P E side) (base4 P φm φp D side (x, (t, p)))
          (uVec (familyT (D.Q0 side) x t p))| := by
    have hEq : fderivWithin ℝ Ψ (coefBox P E side) (base4 P φm φp D side (x, (t, p)))
          (base4T P φm φp D side (x, (t, p)))
        - fderivWithin ℝ Ψ (coefBox P E side) (trace4 P φm φp side t)
          (trace4T P φm φp side t)
        = (fderivWithin ℝ Ψ (coefBox P E side) (base4 P φm φp D side (x, (t, p)))
            (trace4T P φm φp side t)
          - fderivWithin ℝ Ψ (coefBox P E side) (trace4 P φm φp side t)
            (trace4T P φm φp side t))
          + fderivWithin ℝ Ψ (coefBox P E side) (base4 P φm φp D side (x, (t, p)))
            (uVec (familyT (D.Q0 side) x t p)) := by
      rw [hlin]; ring
    rw [hEq]
    exact abs_add_le _ _
  have hstep2 : |fderivWithin ℝ Ψ (coefBox P E side) (base4 P φm φp D side (x, (t, p)))
        (uVec (familyT (D.Q0 side) x t p))| ≤ M * |familyT (D.Q0 side) x t p| := by
    refine (ContinuousLinearMap.le_opNorm
      (fderivWithin ℝ Ψ (coefBox P E side) (base4 P φm φp D side (x, (t, p))))
      (uVec _)).trans ?_
    rw [norm_uVec]
    exact mul_le_mul_of_nonneg_right (hM _ hbase) (abs_nonneg _)
  linarith [hsplit, hstep1, hstep2]
end Rev128SecondOrderBarrier
