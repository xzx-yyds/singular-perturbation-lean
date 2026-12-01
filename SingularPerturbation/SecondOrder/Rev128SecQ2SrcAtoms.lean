import SingularPerturbation.SecondOrder.Rev128SecQ2AtomInst

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
open Set Filter
open scoped Topology ContDiff Pointwise
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.SideJets
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {side : Side} {D : Pieces}
variable {r : ℝ} {J : Set ℝ}
theorem PB.congr {J : Set ℝ} {f g : ℝ × (ℝ × ℝ) → ℝ} {C k : ℝ} {m : ℕ}
    (h : PB p₀ r J f C m k) (hfg : ∀ z, f z = g z) : PB p₀ r J g C m k :=
  ⟨h.Cnn, fun z hz => by rw [← hfg z]; exact h.le z hz⟩
theorem familyP_congr {Q Q' : Family} (h : ∀ ξ t p, Q ξ t p = Q' ξ t p) (ξ t p : ℝ) :
    familyP Q ξ t p = familyP Q' ξ t p := by
  simp only [familyP]
  congr 1
  funext q
  exact h ξ t q
theorem familyT_congr {Q Q' : Family} (h : ∀ ξ t p, Q ξ t p = Q' ξ t p) (ξ t p : ℝ) :
    familyT Q ξ t p = familyT Q' ξ t p := by
  simp only [familyT]
  congr 1
  funext q
  exact h ξ q p
theorem familyXi_congr {Q Q' : Family} {J' : Set ℝ} (h : ∀ ξ t p, Q ξ t p = Q' ξ t p)
    (ξ t p : ℝ) : familyXi J' Q ξ t p = familyXi J' Q' ξ t p := by
  simp only [familyXi]
  congr 1
  funext q
  exact h q t p
theorem familyJet_zero {J' : Set ℝ} {Q : Family} (ξ t p : ℝ) :
    familyJet J' Q 0 0 0 ξ t p = Q ξ t p := by
  simp only [familyJet, iteratedDerivWithin_zero, iteratedDeriv_zero]
theorem uniqueDiffOn_layerDomain (side : Side) : UniqueDiffOn ℝ (layerDomain side) := by
  cases side with
  | minus => simpa only [layerDomain] using uniqueDiffOn_Iic (0 : ℝ)
  | plus => simpa only [layerDomain] using uniqueDiffOn_Ici (0 : ℝ)
theorem zero_mem_layerDomain (side : Side) : (0 : ℝ) ∈ layerDomain side := by
  cases side with
  | minus => simp [layerDomain]
  | plus => simp [layerDomain]
theorem abs_div_le_of {x y d K : ℝ} (hd : 0 < d) (hdy : d ≤ y) (hK : 0 ≤ K)
    (hx : |x| ≤ K * d) : |x / y| ≤ K := by
  have hypos : 0 < y := lt_of_lt_of_le hd hdy
  rw [abs_div, abs_of_pos hypos, div_le_iff₀ hypos]
  exact hx.trans (mul_le_mul_of_nonneg_left hdy hK)
theorem fderivWithin_shift_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : ((ℝ × ℝ × ℝ) × ℝ) → F} {a : (ℝ × ℝ × ℝ) × ℝ}
    (hset : a +ᵥ coefBox P E side = coefBox P E side)
    (hf : ∀ p ∈ coefBox P E side, G (p + a) = G p) :
    ∀ p ∈ coefBox P E side, fderivWithin ℝ G (coefBox P E side) (p + a)
      = fderivWithin ℝ G (coefBox P E side) p := by
  intro p hp
  have h1 : fderivWithin ℝ (fun q => G (q + a)) (coefBox P E side) p
      = fderivWithin ℝ G (a +ᵥ coefBox P E side) (p + a) := fderivWithin_comp_add_right a
  have h2 : fderivWithin ℝ G (a +ᵥ coefBox P E side) (p + a)
      = fderivWithin ℝ G (coefBox P E side) (p + a) := by rw [hset]
  have h3 : fderivWithin ℝ (fun q => G (q + a)) (coefBox P E side) p
      = fderivWithin ℝ G (coefBox P E side) p :=
    fderivWithin_congr (fun q hq => hf q hq) (hf p hp)
  rw [← h3, h1, h2]
theorem exists_global_clm_bound (i : SecondBarrierInputsSimple P φm φp p₀ E)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : ((ℝ × ℝ × ℝ) × ℝ) → F}
    (hshift : ∀ (m : ℤ) p, p ∈ coefBox P E side → G (p + m • boxShift P.T) = G p)
    (hG : ContDiffOn ℝ 1 G (coefBox P E side)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ coefBox P E side, ‖fderivWithin ℝ G (coefBox P E side) p‖ ≤ M := by
  have hT := i.toInputs.h.geometry.period_pos
  have huc := uniqueDiffOn_coefBox (P := P) (E := E) (side := side) i
  have hK : IsCompact (boxStrip P E P.T side) :=
    isCompact_boxStrip (P := P) (E := E) (side := side) i P.T
  have hsub : boxStrip P E P.T side ⊆ coefBox P E side := boxStrip_subset_coefBox P.T side
  have hne : (boxStrip P E P.T side).Nonempty := boxStrip_nonempty i hT.le side
  have hcont : ContinuousOn (fun p => ‖fderivWithin ℝ G (coefBox P E side) p‖)
      (boxStrip P E P.T side) :=
    ((hG.continuousOn_fderivWithin huc le_rfl).mono hsub).norm
  obtain ⟨p₁, hp₁, hmax⟩ := hK.exists_isMaxOn hne hcont
  refine ⟨‖fderivWithin ℝ G (coefBox P E side) p₁‖, norm_nonneg _, fun p hp => ?_⟩
  obtain ⟨m, q, hqmem, rfl⟩ := exists_shift_reduction (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) (side := side) i hp
  have hqcoef : q ∈ coefBox P E side := hsub hqmem
  have hset : (m • boxShift P.T) +ᵥ coefBox P E side = coefBox P E side := by
    rw [← Set.image_vadd]
    ext q'
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa only [vadd_eq_add, add_comm] using
        (coefBox_add_zsmul_mem (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
          (side := side) i m x).mpr hx
    · intro hq'
      exact ⟨q' - m • boxShift P.T,
        (coefBox_add_zsmul_mem (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
          (side := side) i m (q' - m • boxShift P.T)).mp (by simpa using hq'), by simp⟩
  have hCLM := fderivWithin_shift_clm (P := P) (E := E) (side := side) (G := G)
    (a := m • boxShift P.T) hset (hshift m) q hqcoef
  rw [hCLM]
  exact hmax hqmem
theorem abs_sub_le_abs_add (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
theorem div_quotient_split (A B Φ Φ₀ : ℝ) (h : Φ₀ ≠ 0) :
    (A * Φ₀ - Φ * B) / Φ₀ ^ 2 = A / Φ₀ - Φ * B / Φ₀ ^ 2 := by
  field_simp
theorem base4_t_hasDerivAt_at (i : SecondBarrierInputsSimple P φm φp p₀ E) {D : Pieces}
    {x t p : ℝ}
    (hQ0t : HasDerivAt (fun σ => D.Q0 side x σ p) (familyT (D.Q0 side) x t p) t) :
    HasDerivAt (fun s : ℝ => base4 P φm φp D side (x, (s, p)))
      (base4T P φm φp D side (x, (t, p))) t := by
  have hO : HasDerivAt (fun σ : ℝ => outer φm φp side (P.x0 σ) σ)
      (deriv (fun σ => outer φm φp side (P.x0 σ) σ) t) t :=
    ((outer_trace_contDiff (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i side).differentiable
      (by norm_num)).differentiableAt.hasDerivAt
  have hx0 : HasDerivAt P.x0 (deriv P.x0 t) t :=
    (i.toInputs.hx.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hA : HasDerivAt (fun s : ℝ => outer φm φp side (P.x0 s) s + D.Q0 side x s p)
      (deriv (fun σ => outer φm φp side (P.x0 σ) σ) t + familyT (D.Q0 side) x t p) t :=
    hO.add hQ0t
  have h1 : HasDerivAt (fun s : ℝ =>
      (outer φm φp side (P.x0 s) s + D.Q0 side x s p, (P.x0 s, s)))
      ((deriv (fun σ => outer φm φp side (P.x0 σ) σ) t + familyT (D.Q0 side) x t p,
        (deriv P.x0 t, 1))) t :=
    hA.prodMk (hx0.prodMk (hasDerivAt_id t))
  exact h1.prodMk (hasDerivAt_const t (0 : ℝ))
theorem base4_p_hasDerivAt_at {D : Pieces} {x t p : ℝ}
    (hQ0p : HasDerivAt (fun σ => D.Q0 side x t σ) (familyP (D.Q0 side) x t p) p) :
    HasDerivAt (fun s : ℝ => base4 P φm φp D side (x, (t, s)))
      (base4P P φm φp D side (x, (t, p))) p := by
  have hA : HasDerivAt (fun s : ℝ => outer φm φp side (P.x0 t) t + D.Q0 side x t s)
      (familyP (D.Q0 side) x t p) p :=
    hQ0p.const_add (outer φm φp side (P.x0 t) t)
  have h1 : HasDerivAt (fun s : ℝ =>
      (outer φm φp side (P.x0 t) t + D.Q0 side x t s, (P.x0 t, t)))
      ((familyP (D.Q0 side) x t p, ((0 : ℝ), 0))) p :=
    hA.prodMk ((hasDerivAt_const p (P.x0 t)).prodMk (hasDerivAt_const p t))
  exact h1.prodMk (hasDerivAt_const p (0 : ℝ))
noncomputable def atomMul {p₀ : ℝ → ℝ} {r : ℝ} {J : Set ℝ}
    (A B : Atom (p₀ := p₀) (r := r) (J := J)) : Atom (p₀ := p₀) (r := r) (J := J) :=
  { f := fun z => A.f z * B.f z
    dt := fun z => A.dt z * B.f z + A.f z * B.dt z
    dp := fun z => A.dp z * B.f z + A.f z * B.dp z
    has_t := fun z hz => (A.has_t z hz).mul (B.has_t z hz)
    has_p := fun z hz => (A.has_p z hz).mul (B.has_p z hz)
    C := A.C * B.C
    D := A.D * B.C + A.C * B.D
    m := A.m + B.m
    k := A.k + B.k
    bf := A.bf.mul B.bf le_rfl
    bt := by
      simpa only [max_self, min_self] using (A.bt.mul B.bf le_rfl).add (A.bf.mul B.bt le_rfl)
    bp := by
      simpa only [max_self, min_self] using (A.bp.mul B.bf le_rfl).add (A.bf.mul B.bp le_rfl) }
theorem atomMul_f {p₀ : ℝ → ℝ} {r : ℝ} {J : Set ℝ}
    (A B : Atom (p₀ := p₀) (r := r) (J := J)) :
    (atomMul A B).f = fun z => A.f z * B.f z := rfl
theorem atomMul_k {p₀ : ℝ → ℝ} {r : ℝ} {J : Set ℝ}
    (A B : Atom (p₀ := p₀) (r := r) (J := J)) : (atomMul A B).k = A.k + B.k := rfl
noncomputable def atomAdd {p₀ : ℝ → ℝ} {r : ℝ} {J : Set ℝ}
    (A B : Atom (p₀ := p₀) (r := r) (J := J)) : Atom (p₀ := p₀) (r := r) (J := J) :=
  Atom.add (A := A) (B := B)
noncomputable def atomSub {p₀ : ℝ → ℝ} {r : ℝ} {J : Set ℝ}
    (A B : Atom (p₀ := p₀) (r := r) (J := J)) : Atom (p₀ := p₀) (r := r) (J := J) :=
  Atom.sub (A := A) (B := B)
theorem atomAdd_k {p₀ : ℝ → ℝ} {r : ℝ} {J : Set ℝ}
    (A B : Atom (p₀ := p₀) (r := r) (J := J)) :
    (atomAdd A B).k = min A.k B.k := rfl
theorem atomSub_k {p₀ : ℝ → ℝ} {r : ℝ} {J : Set ℝ}
    (A B : Atom (p₀ := p₀) (r := r) (J := J)) :
    (atomSub A B).k = min A.k B.k := rfl
theorem atomAdd_f {p₀ : ℝ → ℝ} {r : ℝ} {J : Set ℝ}
    (A B : Atom (p₀ := p₀) (r := r) (J := J)) :
    (atomAdd A B).f = fun z => A.f z + B.f z := rfl
theorem atomSub_f {p₀ : ℝ → ℝ} {r : ℝ} {J : Set ℝ}
    (A B : Atom (p₀ := p₀) (r := r) (J := J)) :
    (atomSub A B).f = fun z => A.f z - B.f z := rfl
theorem atomMul_apply {p₀ : ℝ → ℝ} {r : ℝ} {J : Set ℝ}
    (A B : Atom (p₀ := p₀) (r := r) (J := J)) (z : ℝ × (ℝ × ℝ)) :
    (atomMul A B).f z = A.f z * B.f z := rfl
theorem atomAdd_apply {p₀ : ℝ → ℝ} {r : ℝ} {J : Set ℝ}
    (A B : Atom (p₀ := p₀) (r := r) (J := J)) (z : ℝ × (ℝ × ℝ)) :
    (atomAdd A B).f z = A.f z + B.f z := rfl
theorem atomSub_apply {p₀ : ℝ → ℝ} {r : ℝ} {J : Set ℝ}
    (A B : Atom (p₀ := p₀) (r := r) (J := J)) (z : ℝ × (ℝ × ℝ)) :
    (atomSub A B).f z = A.f z - B.f z := rfl
noncomputable def atomConst {p₀ : ℝ → ℝ} {r : ℝ} {J : Set ℝ} (c : ℝ) :
    Atom (p₀ := p₀) (r := r) (J := J) where
  f := fun _ => c
  dt := fun _ => 0
  dp := fun _ => 0
  has_t := fun z _ => hasDerivAt_const z.2.1 c
  has_p := fun z _ => hasDerivAt_const z.2.2 c
  C := |c|
  D := 0
  m := 0
  k := 0
  bf := ⟨abs_nonneg c, fun z _ => by simp⟩
  bt := ⟨le_rfl, fun z _ => by simp⟩
  bp := ⟨le_rfl, fun z _ => by simp⟩
noncomputable def xiAtom {p₀ : ℝ → ℝ} {r : ℝ} {J : Set ℝ} :
    Atom (p₀ := p₀) (r := r) (J := J) where
  f := idf
  dt := fun _ => 0
  dp := fun _ => 0
  has_t := fun z _ => hasDerivAt_const z.2.1 z.1
  has_p := fun z _ => hasDerivAt_const z.2.2 z.1
  C := 1
  D := 0
  m := 1
  k := 0
  bf := ⟨zero_le_one, fun z _ => by
    simp only [idf, pow_one, one_mul, abs_nonneg, neg_zero, zero_mul, Real.exp_zero, mul_one]
    linarith [abs_nonneg z.1]⟩
  bt := ⟨le_rfl, fun z _ => by simp⟩
  bp := ⟨le_rfl, fun z _ => by simp⟩
structure SrcPack (P : EquationData) (φm φp : Field) (p₀ : ℝ → ℝ) (E : ℝ) (D : Pieces)
    (side : Side) (r : ℝ) : Type where
  i : SecondBarrierInputsSimple P φm φp p₀ E
  hQ0 : ∀ s, D.Q0 s = Q0cand P φm φp s
  hQ0t : ∀ x t p, x ∈ layerDomain side → |p - p₀ t| < r →
    HasDerivAt (fun σ => D.Q0 side x σ p) (familyT (D.Q0 side) x t p) t
  hQ0p : ∀ x t p, x ∈ layerDomain side → |p - p₀ t| < r →
    HasDerivAt (fun σ => D.Q0 side x t σ) (familyP (D.Q0 side) x t p) p
  hQ1t : ∀ x t p, x ∈ layerDomain side → |p - p₀ t| < r →
    HasDerivAt (fun σ => D.Q1 side x σ p) (familyT (D.Q1 side) x t p) t
  hQ1p : ∀ x t p, x ∈ layerDomain side → |p - p₀ t| < r →
    HasDerivAt (fun σ => D.Q1 side x t σ) (familyP (D.Q1 side) x t p) p
  htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t
  hp0c : Continuous p₀
  hO : ContDiffOn ℝ 1 (Function.uncurry (D.outer2 side)) (sideDomain P side)
  hO2per : ∀ t, D.outer2 side (P.x0 (t + P.T)) (t + P.T) = D.outer2 side (P.x0 t) t
  hp0 : ContDiff ℝ 3 p₀
  hp0per : Function.Periodic p₀ P.T
  B : ℝ
  X : ℝ
  Ct : ℝ
  Cp : ℝ
  κ : ℝ
  hB : ∀ t, |deriv (fun σ => outer φm φp side (P.x0 σ) σ) t| ≤ B
  hX : ∀ t, |deriv P.x0 t| ≤ X
  hCQ : ∀ ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
    |D.Q0 side ξ t p| ≤ Ct * Real.exp (-κ * |ξ|)
  hCQt : ∀ ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
    |familyT (D.Q0 side) ξ t p| ≤ Ct * Real.exp (-κ * |ξ|)
  hCQp : ∀ ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
    |familyP (D.Q0 side) ξ t p| ≤ Cp * Real.exp (-κ * |ξ|)
  hBnn : 0 ≤ B
  hXnn : 0 ≤ X
  hCtnn : 0 ≤ Ct
  hCpnn : 0 ≤ Cp
  hκpos : 0 < κ
  hQ0reg : ContDiffOn ℝ 3 (fun z : ℝ × (ℝ × ℝ) => D.Q0 side z.1 z.2.1 z.2.2)
    (parDom (layerDomain side) p₀ r)
  hQ1reg : ContDiffOn ℝ 2 (fun z : ℝ × (ℝ × ℝ) => D.Q1 side z.1 z.2.1 z.2.2)
    (parDom (layerDomain side) p₀ r)
  C0 : ℝ
  κ0 : ℝ
  C1 : ℝ
  κ1 : ℝ
  d : ℝ
  hC0nn : 0 ≤ C0
  hC1nn : 0 ≤ C1
  hκ0 : 0 < κ0
  hκ1 : 0 < κ1
  hκ0κ : κ ≤ κ0
  hκ1κ : κ ≤ κ1
  hQ0tail : ∀ ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
    ∀ a b c : ℕ, a + b + c ≤ 3 →
      |familyJet (layerDomain side) (D.Q0 side) a b c ξ t p| ≤ C0 * Real.exp (-κ0 * |ξ|)
  hQ1tail : ∀ ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
    ∀ a b c : ℕ, a + b + c ≤ 2 →
      |familyJet (layerDomain side) (D.Q1 side) a b c ξ t p| ≤ C1 * Real.exp (-κ1 * |ξ|)
  hd : 0 < d
  hPhi0 : ∀ t p, |p - p₀ t| < r → d ≤ familyXi (layerDomain side) (D.Q0 side) 0 t p
namespace SrcPack
variable (S : SrcPack P φm φp p₀ E D side r)
noncomputable def chartAtom {Ψ : ((ℝ × ℝ × ℝ) × ℝ) → ℝ}
    (hΨ1 : ContDiffOn ℝ 1 Ψ (coefBox P E side))
    (hshift : ∀ (m : ℤ) p, p ∈ coefBox P E side → Ψ (p + m • boxShift P.T) = Ψ p) :
    Atom p₀ r (layerDomain side) :=
  let m₀ := exists_global_bound S.i hshift hΨ1.continuousOn
  let m₁ := exists_global_fderiv_bound S.i hshift hΨ1
  { f := fun z => Ψ (base4 P φm φp D side z)
    dt := fun z => fderivWithin ℝ Ψ (coefBox P E side) (base4 P φm φp D side z)
      (base4T P φm φp D side z)
    dp := fun z => fderivWithin ℝ Ψ (coefBox P E side) (base4 P φm φp D side z)
      (base4P P φm φp D side z)
    has_t := by
      intro z hz
      obtain ⟨hξ, hp⟩ := hz
      exact atom_t_hasDerivAt (x := z.1) (t := z.2.1) (p := z.2.2) hΨ1
        (base4_mem (D := D) (r := r) S.i S.hQ0 hξ hp S.htube)
        (base4_t_hasDerivAt_at (D := D) S.i (S.hQ0t z.1 z.2.1 z.2.2 hξ hp))
        (base4_eventually_mem_t (D := D) (r := r) S.i S.hQ0 S.htube hξ hp S.hp0c)
    has_p := by
      intro z hz
      obtain ⟨hξ, hp⟩ := hz
      exact atom_p_hasDerivAt (x := z.1) (t := z.2.1) (p := z.2.2) hΨ1
        (base4_mem (D := D) (r := r) S.i S.hQ0 hξ hp S.htube)
        (base4_p_hasDerivAt_at (D := D) (S.hQ0p z.1 z.2.1 z.2.2 hξ hp))
        (base4_eventually_mem_p (D := D) (r := r) S.i S.hQ0 S.htube hξ hp)
    C := m₀.choose
    D := m₁.choose * (S.B + S.X + 1 + S.Ct) + m₁.choose * S.Cp
    m := 0
    k := 0
    bf := ⟨m₀.choose_spec.1, fun z hz => by
      obtain ⟨hξ, hp⟩ := hz
      have h := m₀.choose_spec.2 _ (base4_mem (D := D) (r := r) S.i S.hQ0 hξ hp S.htube)
      simpa only [pow_zero, mul_one, neg_zero, zero_mul, Real.exp_zero] using h⟩
    bt := ⟨add_nonneg (mul_nonneg m₁.choose_spec.1 (by linarith [S.hBnn, S.hXnn, S.hCtnn]))
        (mul_nonneg m₁.choose_spec.1 S.hCpnn), fun z hz => by
      obtain ⟨hξ, hp⟩ := hz
      have hbase := base4_mem (D := D) (r := r) S.i S.hQ0 hξ hp S.htube
      have h1 : |(fderivWithin ℝ Ψ (coefBox P E side) (base4 P φm φp D side z))
          (base4T P φm φp D side z)| ≤ m₁.choose * ‖base4T P φm φp D side z‖ := by
        refine (ContinuousLinearMap.le_opNorm (fderivWithin ℝ Ψ (coefBox P E side)
          (base4 P φm φp D side z)) (base4T P φm φp D side z)).trans ?_
        exact mul_le_mul_of_nonneg_right (m₁.choose_spec.2 _ hbase) (norm_nonneg _)
      have h2 := norm_base4T_le (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
        (side := side) (D := D) S.i S.hB S.hX z
      have h3 := S.hCQt z.1 z.2.1 z.2.2 hξ hp
      have hexp : Real.exp (-S.κ * |z.1|) ≤ 1 := exp_neg_le_one S.hκpos.le (abs_nonneg _)
      have h4 : |familyT (D.Q0 side) z.1 z.2.1 z.2.2| ≤ S.Ct := by
        simpa using h3.trans (mul_le_mul_of_nonneg_left hexp S.hCtnn)
      have h5 : ‖base4T P φm φp D side z‖ ≤ S.B + S.X + 1 + S.Ct := by linarith
      have h6 := mul_le_mul_of_nonneg_left h5 m₁.choose_spec.1
      simp only [pow_zero, mul_one, neg_zero, zero_mul, Real.exp_zero]
      have h7 : (0 : ℝ) ≤ m₁.choose * S.Cp := mul_nonneg m₁.choose_spec.1 S.hCpnn
      calc |(fderivWithin ℝ Ψ (coefBox P E side) (base4 P φm φp D side z))
            (base4T P φm φp D side z)|
          ≤ m₁.choose * ‖base4T P φm φp D side z‖ := h1
        _ ≤ m₁.choose * (S.B + S.X + 1 + S.Ct) := h6
        _ ≤ m₁.choose * (S.B + S.X + 1 + S.Ct) + m₁.choose * S.Cp := by linarith⟩
    bp := ⟨add_nonneg (mul_nonneg m₁.choose_spec.1 (by linarith [S.hBnn, S.hXnn, S.hCtnn]))
        (mul_nonneg m₁.choose_spec.1 S.hCpnn), fun z hz => by
      obtain ⟨hξ, hp⟩ := hz
      have hbase := base4_mem (D := D) (r := r) S.i S.hQ0 hξ hp S.htube
      have h1 : |(fderivWithin ℝ Ψ (coefBox P E side) (base4 P φm φp D side z))
          (base4P P φm φp D side z)| ≤ m₁.choose * ‖base4P P φm φp D side z‖ := by
        refine (ContinuousLinearMap.le_opNorm (fderivWithin ℝ Ψ (coefBox P E side)
          (base4 P φm φp D side z)) (base4P P φm φp D side z)).trans ?_
        exact mul_le_mul_of_nonneg_right (m₁.choose_spec.2 _ hbase) (norm_nonneg _)
      have h2 : ‖base4P P φm φp D side z‖ = |familyP (D.Q0 side) z.1 z.2.1 z.2.2| :=
        norm_base4P_le z
      have h3 := S.hCQp z.1 z.2.1 z.2.2 hξ hp
      have hexp : Real.exp (-S.κ * |z.1|) ≤ 1 := exp_neg_le_one S.hκpos.le (abs_nonneg _)
      have h4 : |familyP (D.Q0 side) z.1 z.2.1 z.2.2| ≤ S.Cp := by
        simpa using h3.trans (mul_le_mul_of_nonneg_left hexp S.hCpnn)
      have h5 := mul_le_mul_of_nonneg_left h4 m₁.choose_spec.1
      simp only [pow_zero, mul_one, neg_zero, zero_mul, Real.exp_zero]
      have h6 : (0 : ℝ) ≤ m₁.choose * (S.B + S.X + 1 + S.Ct) :=
        mul_nonneg m₁.choose_spec.1 (by linarith [S.hBnn, S.hXnn, S.hCtnn])
      calc |(fderivWithin ℝ Ψ (coefBox P E side) (base4 P φm φp D side z))
            (base4P P φm φp D side z)|
          ≤ m₁.choose * ‖base4P P φm φp D side z‖ := h1
        _ = m₁.choose * |familyP (D.Q0 side) z.1 z.2.1 z.2.2| := by rw [h2]
        _ ≤ m₁.choose * S.Cp := h5
        _ ≤ m₁.choose * (S.B + S.X + 1 + S.Ct) + m₁.choose * S.Cp := by linarith⟩ }
theorem chartAtom_f {Ψ : ((ℝ × ℝ × ℝ) × ℝ) → ℝ}
    (hΨ1 : ContDiffOn ℝ 1 Ψ (coefBox P E side))
    (hshift : ∀ (m : ℤ) p, p ∈ coefBox P E side → Ψ (p + m • boxShift P.T) = Ψ p) :
    (S.chartAtom hΨ1 hshift).f = fun z => Ψ (base4 P φm φp D side z) := rfl
theorem chartAtom_k {Ψ : ((ℝ × ℝ × ℝ) × ℝ) → ℝ}
    (hΨ1 : ContDiffOn ℝ 1 Ψ (coefBox P E side))
    (hshift : ∀ (m : ℤ) p, p ∈ coefBox P E side → Ψ (p + m • boxShift P.T) = Ψ p) :
    (S.chartAtom hΨ1 hshift).k = 0 := rfl
noncomputable def diffAt {Ψ : ((ℝ × ℝ × ℝ) × ℝ) → ℝ}
    (hΨ1 : ContDiffOn ℝ 1 Ψ (coefBox P E side))
    (hΨ2 : ContDiffOn ℝ 2 Ψ (coefBox P E side))
    (hshift : ∀ (m : ℤ) p, p ∈ coefBox P E side → Ψ (p + m • boxShift P.T) = Ψ p) :
    Atom p₀ r (layerDomain side) :=
  let m := exists_global_fderiv_bound S.i hshift hΨ1
  let m₂ := exists_global_clm_bound S.i
    (G := fderivWithin ℝ Ψ (coefBox P E side))
    (fun m q hq => by
      have hset : (m • boxShift P.T) +ᵥ coefBox P E side = coefBox P E side := by
        rw [← Set.image_vadd]
        ext q'
        constructor
        · rintro ⟨x, hx, rfl⟩
          simpa only [vadd_eq_add, add_comm] using
            (coefBox_add_zsmul_mem (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
              (side := side) S.i m x).mpr hx
        · intro hq'
          exact ⟨q' - m • boxShift P.T,
            (coefBox_add_zsmul_mem (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
              (side := side) S.i m (q' - m • boxShift P.T)).mp (by simpa using hq'), by simp⟩
      exact fderivWithin_shift_clm (P := P) (E := E) (side := side) (G := Ψ)
        (a := m • boxShift P.T) hset (hshift m) q hq)
    (hΨ2.fderivWithin (uniqueDiffOn_coefBox (P := P) (E := E) (side := side) S.i) (m := 1)
      (by norm_num))
  { f := fun z => Ψ (base4 P φm φp D side z) - Ψ (trace4 P φm φp side z.2.1)
    dt := fun z => fderivWithin ℝ Ψ (coefBox P E side) (base4 P φm φp D side z)
        (base4T P φm φp D side z)
      - fderivWithin ℝ Ψ (coefBox P E side) (trace4 P φm φp side z.2.1)
        (trace4T P φm φp side z.2.1)
    dp := fun z => fderivWithin ℝ Ψ (coefBox P E side) (base4 P φm φp D side z)
      (base4P P φm φp D side z)
    has_t := by
      intro z hz
      obtain ⟨hξ, hp⟩ := hz
      have h1 : HasDerivAt (fun s : ℝ => Ψ (base4 P φm φp D side (z.1, (s, z.2.2))))
          (fderivWithin ℝ Ψ (coefBox P E side) (base4 P φm φp D side z)
            (base4T P φm φp D side z)) z.2.1 :=
        atom_t_hasDerivAt (x := z.1) (t := z.2.1) (p := z.2.2) hΨ1
          (base4_mem (D := D) (r := r) S.i S.hQ0 hξ hp S.htube)
          (base4_t_hasDerivAt_at (D := D) S.i (S.hQ0t z.1 z.2.1 z.2.2 hξ hp))
          (base4_eventually_mem_t (D := D) (r := r) S.i S.hQ0 S.htube hξ hp S.hp0c)
      have h2 : HasDerivAt (fun s : ℝ => Ψ (trace4 P φm φp side s))
          (fderivWithin ℝ Ψ (coefBox P E side) (trace4 P φm φp side z.2.1)
            (trace4T P φm φp side z.2.1)) z.2.1 :=
        atom_t_hasDerivAt_trace (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
          (side := side) S.i hΨ1
      exact h1.sub h2
    has_p := by
      intro z hz
      obtain ⟨hξ, hp⟩ := hz
      have h1 : HasDerivAt (fun s : ℝ => Ψ (base4 P φm φp D side (z.1, (z.2.1, s))))
          (fderivWithin ℝ Ψ (coefBox P E side) (base4 P φm φp D side z)
            (base4P P φm φp D side z)) z.2.2 :=
        atom_p_hasDerivAt (x := z.1) (t := z.2.1) (p := z.2.2) hΨ1
          (base4_mem (D := D) (r := r) S.i S.hQ0 hξ hp S.htube)
          (base4_p_hasDerivAt_at (D := D) (S.hQ0p z.1 z.2.1 z.2.2 hξ hp))
          (base4_eventually_mem_p (D := D) (r := r) S.i S.hQ0 S.htube hξ hp)
      have h2 : HasDerivAt (fun _ : ℝ => Ψ (trace4 P φm φp side z.2.1)) (0 : ℝ) z.2.2 :=
        hasDerivAt_const z.2.2 _
      have hfun : (fun s : ℝ => Ψ (base4 P φm φp D side (z.1, (z.2.1, s)))
          - Ψ (trace4 P φm φp side z.2.1))
          = ((fun s : ℝ => Ψ (base4 P φm φp D side (z.1, (z.2.1, s))))
            - fun _ : ℝ => Ψ (trace4 P φm φp side z.2.1)) := rfl
      rw [hfun]
      simpa using h1.sub h2
    C := m.choose * S.Ct
    D := m₂.choose * (S.B + S.X + 1) * S.Ct + m.choose * S.Ct + m.choose * S.Cp
    m := 0
    k := S.κ
    bf := ⟨mul_nonneg m.choose_spec.1 S.hCtnn, fun z hz => by
      obtain ⟨hξ, hp⟩ := hz
      have hbase := base4_mem (D := D) (r := r) S.i S.hQ0 hξ hp S.htube
      have h1 := abs_atom_diff_le (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
        (side := side) (Ψ := Ψ) (M := m.choose) (D := D) (z := z) S.i hΨ1 m.choose_spec.2 hbase
      have h2 := S.hCQ z.1 z.2.1 z.2.2 hξ hp
      simp only [pow_zero, mul_one]
      calc |Ψ (base4 P φm φp D side z) - Ψ (trace4 P φm φp side z.2.1)|
          ≤ m.choose * |D.Q0 side z.1 z.2.1 z.2.2| := h1
        _ ≤ m.choose * (S.Ct * Real.exp (-S.κ * |z.1|)) :=
            mul_le_mul_of_nonneg_left h2 m.choose_spec.1
        _ = m.choose * S.Ct * Real.exp (-S.κ * |z.1|) := by ring⟩
    bt := ⟨by
        have h1 : (0 : ℝ) ≤ m₂.choose * (S.B + S.X + 1) :=
          mul_nonneg m₂.choose_spec.1 (by linarith [S.hBnn, S.hXnn])
        have h2 : (0 : ℝ) ≤ m.choose * S.Ct := mul_nonneg m.choose_spec.1 S.hCtnn
        have h3 : (0 : ℝ) ≤ m.choose * S.Cp := mul_nonneg m.choose_spec.1 S.hCpnn
        nlinarith [mul_nonneg h1 S.hCtnn], fun z hz => by
      obtain ⟨hξ, hp⟩ := hz
      have hbase := base4_mem (D := D) (r := r) S.i S.hQ0 hξ hp S.htube
      have hW := norm_trace4T_le (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
        (side := side) S.i S.hB S.hX z.2.1
      have h1 := abs_atom_diff_td_le (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
        (side := side) (Ψ := Ψ) (M := m.choose) (M₂ := m₂.choose) (D := D) (E' := S.B + S.X + 1)
        (x := z.1) (t := z.2.1) (p := z.2.2) S.i hΨ2 m.choose_spec.2 m₂.choose_spec.2 hbase hW
      have h2 := S.hCQ z.1 z.2.1 z.2.2 hξ hp
      have h2t := S.hCQt z.1 z.2.1 z.2.2 hξ hp
      have hWnn : (0 : ℝ) ≤ S.B + S.X + 1 := by linarith [S.hBnn, S.hXnn]
      have hb1 : m₂.choose * (S.B + S.X + 1) * |D.Q0 side z.1 z.2.1 z.2.2|
          ≤ (m₂.choose * (S.B + S.X + 1) * S.Ct) * Real.exp (-S.κ * |z.1|) := by
        have hb : (0 : ℝ) ≤ m₂.choose * (S.B + S.X + 1) := mul_nonneg m₂.choose_spec.1 hWnn
        calc m₂.choose * (S.B + S.X + 1) * |D.Q0 side z.1 z.2.1 z.2.2|
            ≤ (m₂.choose * (S.B + S.X + 1)) * (S.Ct * Real.exp (-S.κ * |z.1|)) :=
              mul_le_mul_of_nonneg_left h2 hb
          _ = (m₂.choose * (S.B + S.X + 1) * S.Ct) * Real.exp (-S.κ * |z.1|) := by ring
      have hb2 : m.choose * |familyT (D.Q0 side) z.1 z.2.1 z.2.2|
          ≤ (m.choose * S.Ct) * Real.exp (-S.κ * |z.1|) := by
        calc m.choose * |familyT (D.Q0 side) z.1 z.2.1 z.2.2|
            ≤ m.choose * (S.Ct * Real.exp (-S.κ * |z.1|)) :=
              mul_le_mul_of_nonneg_left h2t m.choose_spec.1
          _ = (m.choose * S.Ct) * Real.exp (-S.κ * |z.1|) := by ring
      have hexpnn : (0 : ℝ) ≤ Real.exp (-S.κ * |z.1|) := (Real.exp_pos _).le
      simp only [pow_zero, mul_one]
      have hcp : (0 : ℝ) ≤ m.choose * S.Cp := mul_nonneg m.choose_spec.1 S.hCpnn
      have hA0 : (0 : ℝ) ≤ m₂.choose * (S.B + S.X + 1) * S.Ct :=
        mul_nonneg (mul_nonneg m₂.choose_spec.1 hWnn) S.hCtnn
      have hB0 : (0 : ℝ) ≤ m.choose * S.Ct := mul_nonneg m.choose_spec.1 S.hCtnn
      calc |fderivWithin ℝ Ψ (coefBox P E side) (base4 P φm φp D side z)
              (base4T P φm φp D side z)
            - fderivWithin ℝ Ψ (coefBox P E side) (trace4 P φm φp side z.2.1)
              (trace4T P φm φp side z.2.1)|
          ≤ m₂.choose * (S.B + S.X + 1) * |D.Q0 side z.1 z.2.1 z.2.2|
            + m.choose * |familyT (D.Q0 side) z.1 z.2.1 z.2.2| := h1
        _ ≤ (m₂.choose * (S.B + S.X + 1) * S.Ct) * Real.exp (-S.κ * |z.1|)
            + (m.choose * S.Ct) * Real.exp (-S.κ * |z.1|) := add_le_add hb1 hb2
        _ ≤ (m₂.choose * (S.B + S.X + 1) * S.Ct + m.choose * S.Ct + m.choose * S.Cp)
              * Real.exp (-S.κ * |z.1|) := by
            nlinarith [mul_nonneg hA0 hexpnn, mul_nonneg hB0 hexpnn, mul_nonneg hcp hexpnn]⟩
    bp := ⟨by
        have h1 : (0 : ℝ) ≤ m₂.choose * (S.B + S.X + 1) :=
          mul_nonneg m₂.choose_spec.1 (by linarith [S.hBnn, S.hXnn])
        have h2 : (0 : ℝ) ≤ m.choose * S.Ct := mul_nonneg m.choose_spec.1 S.hCtnn
        have h3 : (0 : ℝ) ≤ m.choose * S.Cp := mul_nonneg m.choose_spec.1 S.hCpnn
        nlinarith [mul_nonneg h1 S.hCtnn], fun z hz => by
      obtain ⟨hξ, hp⟩ := hz
      have hbase := base4_mem (D := D) (r := r) S.i S.hQ0 hξ hp S.htube
      have h1 := abs_atom_diff_pd_le (P := P) (φm := φm) (φp := φp) (E := E)
        (side := side) (Ψ := Ψ) (M := m.choose) (D := D) (x := z.1) (t := z.2.1) (p := z.2.2)
        m.choose_spec.2 hbase
      have h2 := S.hCQp z.1 z.2.1 z.2.2 hξ hp
      simp only [pow_zero, mul_one]
      have hexpnn : (0 : ℝ) ≤ Real.exp (-S.κ * |z.1|) := (Real.exp_pos _).le
      have h4 : (0 : ℝ) ≤ m₂.choose * (S.B + S.X + 1) * S.Ct :=
        mul_nonneg (mul_nonneg m₂.choose_spec.1 (by linarith [S.hBnn, S.hXnn])) S.hCtnn
      have h5 : (0 : ℝ) ≤ m.choose * S.Ct := mul_nonneg m.choose_spec.1 S.hCtnn
      have h6 : (0 : ℝ) ≤ m.choose * S.Cp := mul_nonneg m.choose_spec.1 S.hCpnn
      calc |fderivWithin ℝ Ψ (coefBox P E side) (base4 P φm φp D side z)
            (base4P P φm φp D side z)|
          ≤ m.choose * |familyP (D.Q0 side) z.1 z.2.1 z.2.2| := h1
        _ ≤ m.choose * (S.Cp * Real.exp (-S.κ * |z.1|)) :=
            mul_le_mul_of_nonneg_left h2 m.choose_spec.1
        _ ≤ (m₂.choose * (S.B + S.X + 1) * S.Ct + m.choose * S.Ct + m.choose * S.Cp)
              * Real.exp (-S.κ * |z.1|) := by
            nlinarith [mul_nonneg h4 hexpnn, mul_nonneg h5 hexpnn, mul_nonneg h6 hexpnn]⟩ }
theorem diffAt_f {Ψ : ((ℝ × ℝ × ℝ) × ℝ) → ℝ}
    (hΨ1 : ContDiffOn ℝ 1 Ψ (coefBox P E side))
    (hΨ2 : ContDiffOn ℝ 2 Ψ (coefBox P E side))
    (hshift : ∀ (m : ℤ) p, p ∈ coefBox P E side → Ψ (p + m • boxShift P.T) = Ψ p) :
    (S.diffAt hΨ1 hΨ2 hshift).f
      = fun z => Ψ (base4 P φm φp D side z) - Ψ (trace4 P φm φp side z.2.1) := rfl
theorem diffAt_k {Ψ : ((ℝ × ℝ × ℝ) × ℝ) → ℝ}
    (hΨ1 : ContDiffOn ℝ 1 Ψ (coefBox P E side))
    (hΨ2 : ContDiffOn ℝ 2 Ψ (coefBox P E side))
    (hshift : ∀ (m : ℤ) p, p ∈ coefBox P E side → Ψ (p + m • boxShift P.T) = Ψ p) :
    (S.diffAt hΨ1 hΨ2 hshift).k = S.κ := rfl
theorem jetPB0 (a b c : ℕ) (habc : a + b + c ≤ 3) :
    PB p₀ r (layerDomain side)
      (fun z => familyJet (layerDomain side) (D.Q0 side) a b c z.1 z.2.1 z.2.2) S.C0 0 S.κ := by
  refine PB.mono_k ?_ S.hκ0κ
  refine ⟨S.hC0nn, fun z hz => ?_⟩
  have h := S.hQ0tail z.1 z.2.1 z.2.2 hz.1 hz.2 a b c habc
  simpa only [pow_zero, mul_one] using h
theorem jetPB1 (a b c : ℕ) (habc : a + b + c ≤ 2) :
    PB p₀ r (layerDomain side)
      (fun z => familyJet (layerDomain side) (D.Q1 side) a b c z.1 z.2.1 z.2.2) S.C1 0 S.κ := by
  refine PB.mono_k ?_ S.hκ1κ
  refine ⟨S.hC1nn, fun z hz => ?_⟩
  have h := S.hQ1tail z.1 z.2.1 z.2.2 hz.1 hz.2 a b c habc
  simpa only [pow_zero, mul_one] using h
theorem jet0_le (a b c : ℕ) (habc : a + b + c ≤ 3) {ξ t p : ℝ}
    (hξ : ξ ∈ layerDomain side) (hp : |p - p₀ t| < r) :
    |familyJet (layerDomain side) (D.Q0 side) a b c ξ t p|
      ≤ S.C0 * Real.exp (-S.κ * |ξ|) := by
  have h := (S.jetPB0 a b c habc).le (ξ, (t, p)) ⟨hξ, hp⟩
  simpa only [pow_zero, mul_one] using h
theorem jet0_le_zero (a b c : ℕ) (habc : a + b + c ≤ 3) {t p : ℝ} (hp : |p - p₀ t| < r) :
    |familyJet (layerDomain side) (D.Q0 side) a b c 0 t p| ≤ S.C0 := by
  have h := S.jet0_le a b c habc (zero_mem_layerDomain side) hp
  simpa using h
theorem layerPhi_le {ξ t p : ℝ} (hξ : ξ ∈ layerDomain side) (hp : |p - p₀ t| < r) :
    |familyXi (layerDomain side) (D.Q0 side) ξ t p| ≤ S.C0 * Real.exp (-S.κ * |ξ|) := by
  have h := S.jet0_le 1 0 0 (by norm_num) hξ hp
  simpa only [familyXi_jet_eq_at] using h
noncomputable def layerPhiAt : Atom p₀ r (layerDomain side) where
  f := fun z => familyXi (layerDomain side) (D.Q0 side) z.1 z.2.1 z.2.2
  dt := fun z => familyJet (layerDomain side) (D.Q0 side) 1 1 0 z.1 z.2.1 z.2.2
  dp := fun z => familyJet (layerDomain side) (D.Q0 side) 1 0 1 z.1 z.2.1 z.2.2
  has_t := fun z hz => familyXi_hasDerivAt_t (J := layerDomain side) (Q := D.Q0 side) (r := r)
    (n := 3) (by norm_num) S.hp0c S.hQ0reg (uniqueDiffOn_parDom_left S.hp0c side r)
    (uniqueDiffOn_layerDomain side) hz
  has_p := fun z hz => familyXi_hasDerivAt_p (J := layerDomain side) (Q := D.Q0 side) (r := r)
    (n := 3) (by norm_num) S.hQ0reg (uniqueDiffOn_parDom_left S.hp0c side r)
    (uniqueDiffOn_layerDomain side) hz
  C := S.C0
  D := S.C0
  m := 0
  k := S.κ
  bf := (S.jetPB0 1 0 0 (by norm_num)).congr (fun z => familyXi_jet_eq_at)
  bt := S.jetPB0 1 1 0 (by norm_num)
  bp := S.jetPB0 1 0 1 (by norm_num)
noncomputable def layerQ1At : Atom p₀ r (layerDomain side) where
  f := fun z => D.Q1 side z.1 z.2.1 z.2.2
  dt := fun z => familyT (D.Q1 side) z.1 z.2.1 z.2.2
  dp := fun z => familyP (D.Q1 side) z.1 z.2.1 z.2.2
  has_t := fun z hz => family_c_hasDerivAt_t (J := layerDomain side) (Q := D.Q1 side) (r := r)
    S.hp0c hz ((S.hQ1reg z hz).of_le (by norm_num))
  has_p := fun z hz => family_c_hasDerivAt_p (J := layerDomain side) (Q := D.Q1 side) (r := r)
    hz ((S.hQ1reg z hz).of_le (by norm_num))
  C := S.C1
  D := S.C1
  m := 0
  k := S.κ
  bf := (S.jetPB1 0 0 0 (by norm_num)).congr
    (fun z => familyJet_zero (Q := D.Q1 side) z.1 z.2.1 z.2.2)
  bt := (S.jetPB1 0 1 0 (by norm_num)).congr
    (fun z => familyT_jet_eq_at (J := layerDomain side) (Q := D.Q1 side))
  bp := (S.jetPB1 0 0 1 (by norm_num)).congr
    (fun z => familyP_jet_eq (J := layerDomain side) (Q := D.Q1 side) z)
noncomputable def layerQ1xiAt : Atom p₀ r (layerDomain side) where
  f := fun z => familyXi (layerDomain side) (D.Q1 side) z.1 z.2.1 z.2.2
  dt := fun z => familyJet (layerDomain side) (D.Q1 side) 1 1 0 z.1 z.2.1 z.2.2
  dp := fun z => familyJet (layerDomain side) (D.Q1 side) 1 0 1 z.1 z.2.1 z.2.2
  has_t := fun z hz => familyXi_hasDerivAt_t (J := layerDomain side) (Q := D.Q1 side) (r := r)
    (n := 2) (by norm_num) S.hp0c S.hQ1reg (uniqueDiffOn_parDom_left S.hp0c side r)
    (uniqueDiffOn_layerDomain side) hz
  has_p := fun z hz => familyXi_hasDerivAt_p (J := layerDomain side) (Q := D.Q1 side) (r := r)
    (n := 2) (by norm_num) S.hQ1reg (uniqueDiffOn_parDom_left S.hp0c side r)
    (uniqueDiffOn_layerDomain side) hz
  C := S.C1
  D := S.C1
  m := 0
  k := S.κ
  bf := (S.jetPB1 1 0 0 (by norm_num)).congr (fun z => familyXi_jet_eq_at)
  bt := S.jetPB1 1 1 0 (by norm_num)
  bp := S.jetPB1 1 0 1 (by norm_num)
noncomputable def layerQ0tAt : Atom p₀ r (layerDomain side) where
  f := fun z => familyT (D.Q0 side) z.1 z.2.1 z.2.2
  dt := fun z => familyJet (layerDomain side) (D.Q0 side) 0 2 0 z.1 z.2.1 z.2.2
  dp := fun z => familyJet (layerDomain side) (D.Q0 side) 0 1 1 z.1 z.2.1 z.2.2
  has_t := fun z hz => familyT_hasDerivAt_t (J := layerDomain side) (Q := D.Q0 side) (r := r)
    (n := 3) (by norm_num) S.hp0c S.hQ0reg (uniqueDiffOn_parDom_left S.hp0c side r) hz
  has_p := fun z hz => familyT_hasDerivAt_p (J := layerDomain side) (Q := D.Q0 side) (r := r)
    (n := 3) (by norm_num) S.hp0c S.hQ0reg (uniqueDiffOn_parDom_left S.hp0c side r) hz
  C := S.C0
  D := S.C0
  m := 0
  k := S.κ
  bf := (S.jetPB0 0 1 0 (by norm_num)).congr (fun z => familyT_jet_eq_at)
  bt := S.jetPB0 0 2 0 (by norm_num)
  bp := S.jetPB0 0 1 1 (by norm_num)
noncomputable def layerQ0pAt : Atom p₀ r (layerDomain side) where
  f := fun z => familyXi (layerDomain side) (D.Q0 side) z.1 z.2.1 z.2.2
    / familyXi (layerDomain side) (D.Q0 side) 0 z.2.1 z.2.2
  dt := fun z => (familyJet (layerDomain side) (D.Q0 side) 1 1 0 z.1 z.2.1 z.2.2
      * familyXi (layerDomain side) (D.Q0 side) 0 z.2.1 z.2.2
      - familyXi (layerDomain side) (D.Q0 side) z.1 z.2.1 z.2.2
        * familyJet (layerDomain side) (D.Q0 side) 1 1 0 0 z.2.1 z.2.2)
    / familyXi (layerDomain side) (D.Q0 side) 0 z.2.1 z.2.2 ^ 2
  dp := fun z => (familyJet (layerDomain side) (D.Q0 side) 1 0 1 z.1 z.2.1 z.2.2
      * familyXi (layerDomain side) (D.Q0 side) 0 z.2.1 z.2.2
      - familyXi (layerDomain side) (D.Q0 side) z.1 z.2.1 z.2.2
        * familyJet (layerDomain side) (D.Q0 side) 1 0 1 0 z.2.1 z.2.2)
    / familyXi (layerDomain side) (D.Q0 side) 0 z.2.1 z.2.2 ^ 2
  has_t := by
    intro z hz
    have hmem0 : ((0 : ℝ), (z.2.1, z.2.2)) ∈ parDom (layerDomain side) p₀ r :=
      ⟨zero_mem_layerDomain side, hz.2⟩
    have h1 := familyXi_hasDerivAt_t (J := layerDomain side) (Q := D.Q0 side) (r := r)
      (n := 3) (by norm_num) S.hp0c S.hQ0reg (uniqueDiffOn_parDom_left S.hp0c side r)
      (uniqueDiffOn_layerDomain side) hz
    have h2 := familyXi_hasDerivAt_t (J := layerDomain side) (Q := D.Q0 side) (r := r)
      (n := 3) (by norm_num) S.hp0c S.hQ0reg (uniqueDiffOn_parDom_left S.hp0c side r)
      (uniqueDiffOn_layerDomain side) hmem0
    exact h1.div h2 (ne_of_gt (lt_of_lt_of_le S.hd (S.hPhi0 z.2.1 z.2.2 hz.2)))
  has_p := by
    intro z hz
    have hmem0 : ((0 : ℝ), (z.2.1, z.2.2)) ∈ parDom (layerDomain side) p₀ r :=
      ⟨zero_mem_layerDomain side, hz.2⟩
    have h1 := familyXi_hasDerivAt_p (J := layerDomain side) (Q := D.Q0 side) (r := r)
      (n := 3) (by norm_num) S.hQ0reg (uniqueDiffOn_parDom_left S.hp0c side r)
      (uniqueDiffOn_layerDomain side) hz
    have h2 := familyXi_hasDerivAt_p (J := layerDomain side) (Q := D.Q0 side) (r := r)
      (n := 3) (by norm_num) S.hQ0reg (uniqueDiffOn_parDom_left S.hp0c side r)
      (uniqueDiffOn_layerDomain side) hmem0
    exact h1.div h2 (ne_of_gt (lt_of_lt_of_le S.hd (S.hPhi0 z.2.1 z.2.2 hz.2)))
  C := S.C0 / S.d
  D := S.C0 / S.d + S.C0 ^ 2 / S.d ^ 2
  m := 0
  k := S.κ
  bf := ⟨div_nonneg S.hC0nn S.hd.le, fun z hz => by
    obtain ⟨hξ, hp⟩ := hz
    have hΦ := S.layerPhi_le hξ hp
    have h2 := S.hPhi0 z.2.1 z.2.2 hp
    have hpos : 0 < familyXi (layerDomain side) (D.Q0 side) 0 z.2.1 z.2.2 :=
      lt_of_lt_of_le S.hd h2
    have hx : |familyXi (layerDomain side) (D.Q0 side) z.1 z.2.1 z.2.2|
        ≤ ((S.C0 * Real.exp (-S.κ * |z.1|)) / S.d) * S.d := by
      have he : ((S.C0 * Real.exp (-S.κ * |z.1|)) / S.d) * S.d
          = S.C0 * Real.exp (-S.κ * |z.1|) :=
        div_mul_cancel₀ _ (ne_of_gt S.hd)
      rw [he]
      exact hΦ
    have hmain := abs_div_le_of S.hd h2
      (div_nonneg (mul_nonneg S.hC0nn (Real.exp_pos _).le) S.hd.le) hx
    simp only [pow_zero, mul_one]
    calc |familyXi (layerDomain side) (D.Q0 side) z.1 z.2.1 z.2.2
          / familyXi (layerDomain side) (D.Q0 side) 0 z.2.1 z.2.2|
        ≤ (S.C0 * Real.exp (-S.κ * |z.1|)) / S.d := hmain
      _ = S.C0 / S.d * Real.exp (-S.κ * |z.1|) := by ring⟩
  bt := ⟨add_nonneg (div_nonneg S.hC0nn S.hd.le)
      (div_nonneg (pow_nonneg S.hC0nn 2) (pow_nonneg S.hd.le 2)), fun z hz => by
    obtain ⟨hξ, hp⟩ := hz
    have h2 := S.hPhi0 z.2.1 z.2.2 hp
    have hpos : 0 < familyXi (layerDomain side) (D.Q0 side) 0 z.2.1 z.2.2 :=
      lt_of_lt_of_le S.hd h2
    have hA := S.jet0_le 1 1 0 (by norm_num) hξ hp
    have hB := S.jet0_le_zero 1 1 0 (by norm_num) hp
    have hΦ := S.layerPhi_le hξ hp
    have hepos : (0 : ℝ) < Real.exp (-S.κ * |z.1|) := Real.exp_pos _

    have hq1 : |familyJet (layerDomain side) (D.Q0 side) 1 1 0 z.1 z.2.1 z.2.2
          / familyXi (layerDomain side) (D.Q0 side) 0 z.2.1 z.2.2|
        ≤ (S.C0 * Real.exp (-S.κ * |z.1|)) / S.d := by
      refine abs_div_le_of S.hd h2
        (div_nonneg (mul_nonneg S.hC0nn hepos.le) S.hd.le) ?_
      have he : ((S.C0 * Real.exp (-S.κ * |z.1|)) / S.d) * S.d
          = S.C0 * Real.exp (-S.κ * |z.1|) :=
        div_mul_cancel₀ _ (ne_of_gt S.hd)
      rw [he]
      exact hA

    have hq2 : |familyXi (layerDomain side) (D.Q0 side) z.1 z.2.1 z.2.2
          * familyJet (layerDomain side) (D.Q0 side) 1 1 0 0 z.2.1 z.2.2
          / familyXi (layerDomain side) (D.Q0 side) 0 z.2.1 z.2.2 ^ 2|
        ≤ S.C0 ^ 2 * Real.exp (-S.κ * |z.1|) / S.d ^ 2 := by
      have hd2 : 0 < S.d ^ 2 := pow_pos S.hd 2
      have hy2 : S.d ^ 2 ≤ familyXi (layerDomain side) (D.Q0 side) 0 z.2.1 z.2.2 ^ 2 := by
        nlinarith [S.hd, h2]
      refine abs_div_le_of hd2 hy2
        (div_nonneg (mul_nonneg (pow_nonneg S.hC0nn 2) hepos.le) (pow_nonneg S.hd.le 2)) ?_
      have he : (S.C0 ^ 2 * Real.exp (-S.κ * |z.1|) / S.d ^ 2) * S.d ^ 2
          = S.C0 ^ 2 * Real.exp (-S.κ * |z.1|) :=
        div_mul_cancel₀ _ (ne_of_gt (pow_pos S.hd 2))
      rw [he, abs_mul]
      have hC : (0 : ℝ) ≤ Real.exp (-S.κ * |z.1|) := hepos.le
      calc |familyXi (layerDomain side) (D.Q0 side) z.1 z.2.1 z.2.2|
            * |familyJet (layerDomain side) (D.Q0 side) 1 1 0 0 z.2.1 z.2.2|
          ≤ (S.C0 * Real.exp (-S.κ * |z.1|)) * S.C0 :=
            mul_le_mul hΦ hB (abs_nonneg _) (mul_nonneg S.hC0nn hepos.le)
        _ = S.C0 ^ 2 * Real.exp (-S.κ * |z.1|) := by ring
    have hsplit := div_quotient_split
      (familyJet (layerDomain side) (D.Q0 side) 1 1 0 z.1 z.2.1 z.2.2)
      (familyJet (layerDomain side) (D.Q0 side) 1 1 0 0 z.2.1 z.2.2)
      (familyXi (layerDomain side) (D.Q0 side) z.1 z.2.1 z.2.2)
      (familyXi (layerDomain side) (D.Q0 side) 0 z.2.1 z.2.2) (ne_of_gt hpos)
    simp only [pow_zero, mul_one]
    calc |(familyJet (layerDomain side) (D.Q0 side) 1 1 0 z.1 z.2.1 z.2.2
            * familyXi (layerDomain side) (D.Q0 side) 0 z.2.1 z.2.2
          - familyXi (layerDomain side) (D.Q0 side) z.1 z.2.1 z.2.2
            * familyJet (layerDomain side) (D.Q0 side) 1 1 0 0 z.2.1 z.2.2)
          / familyXi (layerDomain side) (D.Q0 side) 0 z.2.1 z.2.2 ^ 2|
        = |familyJet (layerDomain side) (D.Q0 side) 1 1 0 z.1 z.2.1 z.2.2
              / familyXi (layerDomain side) (D.Q0 side) 0 z.2.1 z.2.2
            - familyXi (layerDomain side) (D.Q0 side) z.1 z.2.1 z.2.2
              * familyJet (layerDomain side) (D.Q0 side) 1 1 0 0 z.2.1 z.2.2
              / familyXi (layerDomain side) (D.Q0 side) 0 z.2.1 z.2.2 ^ 2| := by rw [hsplit]
      _ ≤ |familyJet (layerDomain side) (D.Q0 side) 1 1 0 z.1 z.2.1 z.2.2
              / familyXi (layerDomain side) (D.Q0 side) 0 z.2.1 z.2.2|
            + |familyXi (layerDomain side) (D.Q0 side) z.1 z.2.1 z.2.2
              * familyJet (layerDomain side) (D.Q0 side) 1 1 0 0 z.2.1 z.2.2
              / familyXi (layerDomain side) (D.Q0 side) 0 z.2.1 z.2.2 ^ 2| := abs_sub_le_abs_add _ _
      _ ≤ (S.C0 * Real.exp (-S.κ * |z.1|)) / S.d
            + S.C0 ^ 2 * Real.exp (-S.κ * |z.1|) / S.d ^ 2 := add_le_add hq1 hq2
      _ = (S.C0 / S.d + S.C0 ^ 2 / S.d ^ 2) * Real.exp (-S.κ * |z.1|) := by ring⟩
  bp := ⟨add_nonneg (div_nonneg S.hC0nn S.hd.le)
      (div_nonneg (pow_nonneg S.hC0nn 2) (pow_nonneg S.hd.le 2)), fun z hz => by
    obtain ⟨hξ, hp⟩ := hz
    have h2 := S.hPhi0 z.2.1 z.2.2 hp
    have hpos : 0 < familyXi (layerDomain side) (D.Q0 side) 0 z.2.1 z.2.2 :=
      lt_of_lt_of_le S.hd h2
    have hA := S.jet0_le 1 0 1 (by norm_num) hξ hp
    have hB := S.jet0_le_zero 1 0 1 (by norm_num) hp
    have hΦ := S.layerPhi_le hξ hp
    have hepos : (0 : ℝ) < Real.exp (-S.κ * |z.1|) := Real.exp_pos _
    have hq1 : |familyJet (layerDomain side) (D.Q0 side) 1 0 1 z.1 z.2.1 z.2.2
          / familyXi (layerDomain side) (D.Q0 side) 0 z.2.1 z.2.2|
        ≤ (S.C0 * Real.exp (-S.κ * |z.1|)) / S.d := by
      refine abs_div_le_of S.hd h2
        (div_nonneg (mul_nonneg S.hC0nn hepos.le) S.hd.le) ?_
      have he : ((S.C0 * Real.exp (-S.κ * |z.1|)) / S.d) * S.d
          = S.C0 * Real.exp (-S.κ * |z.1|) :=
        div_mul_cancel₀ _ (ne_of_gt S.hd)
      rw [he]
      exact hA
    have hq2 : |familyXi (layerDomain side) (D.Q0 side) z.1 z.2.1 z.2.2
          * familyJet (layerDomain side) (D.Q0 side) 1 0 1 0 z.2.1 z.2.2
          / familyXi (layerDomain side) (D.Q0 side) 0 z.2.1 z.2.2 ^ 2|
        ≤ S.C0 ^ 2 * Real.exp (-S.κ * |z.1|) / S.d ^ 2 := by
      have hd2 : 0 < S.d ^ 2 := pow_pos S.hd 2
      have hy2 : S.d ^ 2 ≤ familyXi (layerDomain side) (D.Q0 side) 0 z.2.1 z.2.2 ^ 2 := by
        nlinarith [S.hd, h2]
      refine abs_div_le_of hd2 hy2
        (div_nonneg (mul_nonneg (pow_nonneg S.hC0nn 2) hepos.le) (pow_nonneg S.hd.le 2)) ?_
      have he : (S.C0 ^ 2 * Real.exp (-S.κ * |z.1|) / S.d ^ 2) * S.d ^ 2
          = S.C0 ^ 2 * Real.exp (-S.κ * |z.1|) :=
        div_mul_cancel₀ _ (ne_of_gt (pow_pos S.hd 2))
      rw [he, abs_mul]
      calc |familyXi (layerDomain side) (D.Q0 side) z.1 z.2.1 z.2.2|
            * |familyJet (layerDomain side) (D.Q0 side) 1 0 1 0 z.2.1 z.2.2|
          ≤ (S.C0 * Real.exp (-S.κ * |z.1|)) * S.C0 :=
            mul_le_mul hΦ hB (abs_nonneg _) (mul_nonneg S.hC0nn hepos.le)
        _ = S.C0 ^ 2 * Real.exp (-S.κ * |z.1|) := by ring
    have hsplit := div_quotient_split
      (familyJet (layerDomain side) (D.Q0 side) 1 0 1 z.1 z.2.1 z.2.2)
      (familyJet (layerDomain side) (D.Q0 side) 1 0 1 0 z.2.1 z.2.2)
      (familyXi (layerDomain side) (D.Q0 side) z.1 z.2.1 z.2.2)
      (familyXi (layerDomain side) (D.Q0 side) 0 z.2.1 z.2.2) (ne_of_gt hpos)
    simp only [pow_zero, mul_one]
    calc |(familyJet (layerDomain side) (D.Q0 side) 1 0 1 z.1 z.2.1 z.2.2
            * familyXi (layerDomain side) (D.Q0 side) 0 z.2.1 z.2.2
          - familyXi (layerDomain side) (D.Q0 side) z.1 z.2.1 z.2.2
            * familyJet (layerDomain side) (D.Q0 side) 1 0 1 0 z.2.1 z.2.2)
          / familyXi (layerDomain side) (D.Q0 side) 0 z.2.1 z.2.2 ^ 2|
        = |familyJet (layerDomain side) (D.Q0 side) 1 0 1 z.1 z.2.1 z.2.2
              / familyXi (layerDomain side) (D.Q0 side) 0 z.2.1 z.2.2
            - familyXi (layerDomain side) (D.Q0 side) z.1 z.2.1 z.2.2
              * familyJet (layerDomain side) (D.Q0 side) 1 0 1 0 z.2.1 z.2.2
              / familyXi (layerDomain side) (D.Q0 side) 0 z.2.1 z.2.2 ^ 2| := by rw [hsplit]
      _ ≤ |familyJet (layerDomain side) (D.Q0 side) 1 0 1 z.1 z.2.1 z.2.2
              / familyXi (layerDomain side) (D.Q0 side) 0 z.2.1 z.2.2|
            + |familyXi (layerDomain side) (D.Q0 side) z.1 z.2.1 z.2.2
              * familyJet (layerDomain side) (D.Q0 side) 1 0 1 0 z.2.1 z.2.2
              / familyXi (layerDomain side) (D.Q0 side) 0 z.2.1 z.2.2 ^ 2| := abs_sub_le_abs_add _ _
      _ ≤ (S.C0 * Real.exp (-S.κ * |z.1|)) / S.d
            + S.C0 ^ 2 * Real.exp (-S.κ * |z.1|) / S.d ^ 2 := add_le_add hq1 hq2
      _ = (S.C0 / S.d + S.C0 ^ 2 / S.d ^ 2) * Real.exp (-S.κ * |z.1|) := by ring⟩
theorem familyP_Q0 (S : SrcPack P φm φp p₀ E D side r) (ξ t p : ℝ) :
    familyP (D.Q0 side) ξ t p = familyP (Q0cand P φm φp side) ξ t p :=
  familyP_congr (fun a b c => congrFun (congrFun (congrFun (S.hQ0 side) a) b) c) ξ t p
theorem familyXi_Q0 (S : SrcPack P φm φp p₀ E D side r) (ξ t p : ℝ) :
    familyXi (layerDomain side) (D.Q0 side) ξ t p
      = familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p :=
  familyXi_congr (fun a b c => congrFun (congrFun (congrFun (S.hQ0 side) a) b) c) ξ t p
theorem layerQ0pAt_f {z : ℝ × (ℝ × ℝ)} (hξ : z.1 ∈ layerDomain side)
    (hp : |z.2.2 - p₀ z.2.1| < r) :
    (S.layerQ0pAt).f z = familyP (D.Q0 side) z.1 z.2.1 z.2.2 := by
  have ht := S.htube z.2.1 z.2.2 hp
  have hbr := Q0cand_parameter_bridge (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) S.i
    side z.1 z.2.1 z.2.2 hξ ht.1 ht.2
  show familyXi (layerDomain side) (D.Q0 side) z.1 z.2.1 z.2.2
      / familyXi (layerDomain side) (D.Q0 side) 0 z.2.1 z.2.2
    = familyP (D.Q0 side) z.1 z.2.1 z.2.2
  rw [familyXi_Q0 S z.1 z.2.1 z.2.2, familyXi_Q0 S 0 z.2.1 z.2.2,
    familyP_Q0 S z.1 z.2.1 z.2.2, hbr]
theorem layerQ0_le {ξ t p : ℝ} (hξ : ξ ∈ layerDomain side) (hp : |p - p₀ t| < r) :
    |D.Q0 side ξ t p| ≤ S.Ct * Real.exp (-S.κ * |ξ|) := S.hCQ ξ t p hξ hp
theorem layerQ0t_le {ξ t p : ℝ} (hξ : ξ ∈ layerDomain side) (hp : |p - p₀ t| < r) :
    |familyT (D.Q0 side) ξ t p| ≤ S.Ct * Real.exp (-S.κ * |ξ|) := S.hCQt ξ t p hξ hp
theorem layerQ0p_le {ξ t p : ℝ} (hξ : ξ ∈ layerDomain side) (hp : |p - p₀ t| < r) :
    |familyP (D.Q0 side) ξ t p| ≤ S.Cp * Real.exp (-S.κ * |ξ|) := S.hCQp ξ t p hξ hp
end SrcPack
end Rev128SecondOrderBarrier
