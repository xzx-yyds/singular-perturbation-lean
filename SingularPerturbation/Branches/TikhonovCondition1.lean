import SingularPerturbation.MathlibBridge

open Real Filter
open scoped Topology
namespace DiplomP2
def IsPhaseSolution (f : ℝ → ℝ) (y z : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, HasDerivAt y (z t) t) ∧ (∀ t : ℝ, HasDerivAt z (f (y t)) t)
theorem hasDerivAt_pow_two {z : ℝ → ℝ} {f : ℝ → ℝ} {s : ℝ} (h : HasDerivAt z (f s) s) :
    HasDerivAt (fun u : ℝ => z u ^ 2) (2 * z s * f s) s := by
  have hp := h.pow 2
  rw [show z ^ 2 = fun u : ℝ => z u ^ 2 from rfl] at hp
  convert hp using 1
  ring
theorem hasDerivAt_id_pow_two {s : ℝ} :
    HasDerivAt (fun u : ℝ => u ^ 2) (2 * s) s := by
  have hp := (hasDerivAt_id s).pow 2
  rw [show (id : ℝ → ℝ) ^ 2 = fun u : ℝ => u ^ 2 from rfl] at hp
  convert hp using 1
  simp
theorem hasDerivAt_id_pow_three {s : ℝ} :
    HasDerivAt (fun u : ℝ => u ^ 3) (3 * s ^ 2) s := by
  have hp := (hasDerivAt_id s).pow 3
  rw [show (id : ℝ → ℝ) ^ 3 = fun u : ℝ => u ^ 3 from rfl] at hp
  convert hp using 1
  simp
theorem phase_second_order {f : ℝ → ℝ} {y z : ℝ → ℝ} (h : IsPhaseSolution f y z) :
    (∀ t : ℝ, deriv y t = z t) ∧ ∀ t : ℝ, HasDerivAt (deriv y) (f (y t)) t := by
  constructor
  · intro t
    exact (h.1 t).deriv
  · intro t
    have hzy : deriv y = z := funext fun s => (h.1 s).deriv
    rw [hzy]
    exact h.2 t
noncomputable def phaseEnergy (F : ℝ → ℝ) (y₀ : ℝ) (y z : ℝ → ℝ) (t : ℝ) : ℝ :=
  z t ^ 2 / 2 - (F (y t) - F y₀)
theorem phaseEnergy_const {f F : ℝ → ℝ} {y z : ℝ → ℝ} {y₀ : ℝ}
    (hF : ∀ u : ℝ, HasDerivAt F (f u) u) (h : IsPhaseSolution f y z) :
    ∀ t : ℝ, phaseEnergy F y₀ y z t = phaseEnergy F y₀ y z 0 := by
  have hE : ∀ s : ℝ,
      HasDerivAt (fun u : ℝ => z u ^ 2 / 2 - (F (y u) - F y₀)) 0 s := by
    intro s
    have hz := hasDerivAt_pow_two (z := z) (f := fun u => f (y u)) (s := s) (h.2 s)
    have hA : HasDerivAt (fun u : ℝ => z u ^ 2 / 2) ((2 * z s * f (y s)) / 2) s :=
      hz.div_const 2
    have hB : HasDerivAt (fun u : ℝ => F (y u) - F y₀) (f (y s) * z s) s := by
      have hcomp : HasDerivAt (F ∘ y) (f (y s) * z s) s :=
        (hF (y s)).comp s (h.1 s)
      simpa [Function.comp_def] using hcomp.sub_const (F y₀)
    have hsub := hA.sub hB
    have hval : (2 * z s * f (y s)) / 2 - f (y s) * z s = 0 := by ring
    rw [hval] at hsub
    have hfun : ((fun u : ℝ => z u ^ 2 / 2) - fun u : ℝ => F (y u) - F y₀)
        = fun u : ℝ => z u ^ 2 / 2 - (F (y u) - F y₀) := rfl
    rw [hfun] at hsub
    exact hsub
  have hdiff : Differentiable ℝ (fun u : ℝ => z u ^ 2 / 2 - (F (y u) - F y₀)) :=
    fun s => (hE s).differentiableAt
  have hderiv : ∀ s : ℝ,
      deriv (fun u : ℝ => z u ^ 2 / 2 - (F (y u) - F y₀)) s = 0 :=
    fun s => (hE s).deriv
  intro t
  have hconst := is_const_of_deriv_eq_zero hdiff hderiv t 0
  simpa [phaseEnergy] using hconst
theorem separatrix_sq {f F : ℝ → ℝ} {y z : ℝ → ℝ} {y₀ : ℝ}
    (hF : ∀ u : ℝ, HasDerivAt F (f u) u) (h : IsPhaseSolution f y z)
    (hy0 : y 0 = y₀) (hz0 : z 0 = 0) :
    ∀ t : ℝ, z t ^ 2 = 2 * (F (y t) - F y₀) := by
  intro t
  have hc := phaseEnergy_const (y₀ := y₀) hF h t
  rw [phaseEnergy, phaseEnergy, hy0, hz0] at hc
  linarith
theorem separatrix_branch {f F : ℝ → ℝ} {y z : ℝ → ℝ} {y₀ : ℝ}
    (hF : ∀ u : ℝ, HasDerivAt F (f u) u) (h : IsPhaseSolution f y z)
    (hy0 : y 0 = y₀) (hz0 : z 0 = 0) :
    ∀ t : ℝ, z t = Real.sqrt (2 * (F (y t) - F y₀)) ∨
      z t = -Real.sqrt (2 * (F (y t) - F y₀)) := by
  intro t
  have hsq := separatrix_sq hF h hy0 hz0 t
  have hw : 0 ≤ 2 * (F (y t) - F y₀) := by
    rw [← hsq]
    exact sq_nonneg (z t)
  have hsqw : z t ^ 2 = (Real.sqrt (2 * (F (y t) - F y₀))) ^ 2 := by
    rw [Real.sq_sqrt hw]
    exact hsq
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hsqw
def linearizedMatrix (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; c, 0]
theorem det_linearized_sub_smul (c lam : ℝ) :
    (linearizedMatrix c - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = lam ^ 2 - c := by
  simp [linearizedMatrix, Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply]
  ring
theorem saddle_char_roots (c : ℝ) (hc : 0 < c) :
    (Real.sqrt c) ^ 2 = c ∧ (-Real.sqrt c) ^ 2 = c ∧
      Real.sqrt c ≠ 0 ∧ Real.sqrt c ≠ -Real.sqrt c := by
  have hpos : 0 < Real.sqrt c := Real.sqrt_pos_of_pos hc
  refine ⟨Real.sq_sqrt hc.le, ?_, hpos.ne', ?_⟩
  · rw [neg_sq, Real.sq_sqrt hc.le]
  · intro h
    linarith
theorem center_char_roots (c : ℝ) (hc : c < 0) :
    (Complex.I * (Real.sqrt (-c) : ℂ)) ^ 2 = (c : ℂ) ∧
      (-(Complex.I * (Real.sqrt (-c) : ℂ))) ^ 2 = (c : ℂ) := by
  have hnc : 0 ≤ -c := le_of_lt (neg_pos.mpr hc)
  have hsq : ((Real.sqrt (-c) : ℂ)) ^ 2 = ((-c : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hnc]
  have h1 : (Complex.I * (Real.sqrt (-c) : ℂ)) ^ 2 = (c : ℂ) := by
    calc (Complex.I * (Real.sqrt (-c) : ℂ)) ^ 2
        = Complex.I ^ 2 * (Real.sqrt (-c) : ℂ) ^ 2 := by ring
      _ = (-1 : ℂ) * ((-c : ℝ) : ℂ) := by rw [Complex.I_sq, hsq]
      _ = (c : ℂ) := by push_cast; ring
  exact ⟨h1, by rw [neg_sq]; exact h1⟩
theorem no_real_root_of_neg (c : ℝ) (hc : c < 0) (lam : ℝ) : lam ^ 2 ≠ c := by
  intro h
  nlinarith [sq_nonneg lam]
theorem sq_eq_of_pos (c : ℝ) (hc : 0 < c) {lam : ℝ} (h : lam ^ 2 = c) :
    lam = Real.sqrt c ∨ lam = -Real.sqrt c := by
  have hsq : lam ^ 2 = (Real.sqrt c) ^ 2 := by rw [Real.sq_sqrt hc.le]; exact h
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
noncomputable def quadPrimitive (a y : ℝ) : ℝ := a * y ^ 2 / 2 - y ^ 3 / 3
theorem quadPrimitive_hasDerivAt (a y : ℝ) :
    HasDerivAt (fun u : ℝ => quadPrimitive a u) (y * (a - y)) y := by
  have hA : HasDerivAt (fun u : ℝ => a * u ^ 2 / 2) (a * (2 * y) / 2) y :=
    (hasDerivAt_id_pow_two.const_mul a).div_const 2
  have hB : HasDerivAt (fun u : ℝ => u ^ 3 / 3) ((3 * y ^ 2) / 3) y :=
    hasDerivAt_id_pow_three.div_const 3
  have h := hA.sub hB
  have hval : a * (2 * y) / 2 - 3 * y ^ 2 / 3 = y * (a - y) := by ring
  rw [hval] at h
  have hfun : ((fun u : ℝ => a * u ^ 2 / 2) - fun u : ℝ => u ^ 3 / 3)
      = fun u : ℝ => quadPrimitive a u := by
    funext u
    simp only [Pi.sub_apply, quadPrimitive]
  rw [hfun] at h
  exact h
theorem quadPrimitive_return (a : ℝ) :
    quadPrimitive a (3 * a / 2) - quadPrimitive a 0 = 0 := by
  unfold quadPrimitive
  ring
theorem quadPrimitive_eq_zero_iff (a : ℝ) (y : ℝ) :
    quadPrimitive a y = 0 ↔ y = 0 ∨ y = 3 * a / 2 := by
  constructor
  · intro h
    have h' : y ^ 2 * (3 * a - 2 * y) = 0 := by
      have h6 : quadPrimitive a y = y ^ 2 * (3 * a - 2 * y) / 6 := by
        unfold quadPrimitive
        ring
      rw [h6] at h
      field_simp at h
      linarith
    rcases mul_eq_zero.mp h' with h2 | h2
    · left
      exact (pow_eq_zero_iff (by norm_num : 2 ≠ 0)).mp h2
    · right
      linarith
  · rintro (rfl | rfl)
    · unfold quadPrimitive
      ring
    · unfold quadPrimitive
      ring
theorem quadPrimitive_pos (a : ℝ) {y : ℝ}
    (hy0 : 0 < y) (hy1 : y < 3 * a / 2) : 0 < quadPrimitive a y := by
  have h : quadPrimitive a y = y ^ 2 * (3 * a - 2 * y) / 6 := by
    unfold quadPrimitive
    ring
  rw [h]
  have hy2 : 0 < y ^ 2 := by positivity
  have h3a : 0 < 3 * a - 2 * y := by linarith
  positivity
structure TikhonovProblem where
  H : ℝ
  a : ℝ
  b : ℝ
  y0 : ℝ → ℝ
  f : ℝ → ℝ → ℝ → ℝ
def tikhonovDomain (p : TikhonovProblem) : Set (ℝ × ℝ × ℝ) :=
  {q | q.1 ∈ Set.Icc (0 : ℝ) 1 ∧ q.2.1 ∈ Set.Icc p.a p.b ∧ q.2.2 ∈ Set.Icc (0 : ℝ) p.H}
def tikhonovFunction (p : TikhonovProblem) : ℝ × ℝ × ℝ → ℝ :=
  fun q => p.f q.2.1 q.2.2 q.1
def TikhonovCondition1 (p : TikhonovProblem) : Prop :=
  ContDiffOn ℝ 1 (tikhonovFunction p) (tikhonovDomain p)
def IsStableDegenerateSolution (p : TikhonovProblem) (φ : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc 0 p.H, p.f (φ x) x 0 = 0) ∧
  (∀ x ∈ Set.Icc 0 p.H, φ x ∈ Set.Icc p.a p.b) ∧
  (∀ x ∈ Set.Icc 0 p.H, deriv (fun y => p.f y x 0) (φ x) < 0) ∧
  (∀ x ∈ Set.Icc 0 p.H, ∃ δ : ℝ, 0 < δ ∧
    ∀ y : ℝ, |y - φ x| < δ → p.f y x 0 = 0 → y = φ x)
def InInfluenceDomain (p : TikhonovProblem) (φ : ℝ → ℝ) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ zt : ℝ → ℝ,
    (∀ ξ ∈ Set.Ici (0 : ℝ), HasDerivAt zt (p.f (zt ξ) 0 0) ξ) ∧
    zt 0 = p.y0 ε ∧
    (∀ ξ ∈ Set.Ici (0 : ℝ), zt ξ ∈ Set.Icc p.a p.b) ∧
    Tendsto zt atTop (𝓝 (φ 0))
def IsTikhonovSolution (p : TikhonovProblem) (ε : ℝ) (y : ℝ → ℝ) : Prop :=
  ContinuousOn y (Set.Icc 0 p.H) ∧
  (∀ x ∈ Set.Ioo 0 p.H, HasDerivAt y (p.f (y x) x ε / ε) x) ∧
  y 0 = p.y0 ε
def TikhonovStatement : Prop :=
  ∀ (p : TikhonovProblem) (φ : ℝ → ℝ),
    TikhonovCondition1 p → IsStableDegenerateSolution p φ → InInfluenceDomain p φ →
    ∃ Y : ℝ → ℝ → ℝ,
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), IsTikhonovSolution p ε (Y ε)) ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → ℝ, IsTikhonovSolution p ε y →
        ∀ x ∈ Set.Icc 0 p.H, y x = Y ε x) ∧
      (∀ δ : ℝ, 0 < δ →
        TendstoUniformlyOn (fun (ε : ℝ) (x : ℝ) => Y ε x) φ (𝓝[>] (0 : ℝ))
          (Set.Icc δ p.H))
def exampleProblem (H : ℝ) : TikhonovProblem where
  H := H
  a := -1
  b := 4
  y0 := fun ε => 1 + 3 * ε
  f := fun y x _ => x - y
noncomputable def exampleSol (ε x : ℝ) : ℝ :=
  (1 + 4 * ε) * Real.exp (-x / ε) + x - ε
theorem exampleSol_hasDerivAt (ε : ℝ) (hε : ε ≠ 0) (x : ℝ) :
    HasDerivAt (fun u : ℝ => exampleSol ε u)
      (1 - (1 + 4 * ε) / ε * Real.exp (-x / ε)) x := by
  have hid : HasDerivAt (fun u : ℝ => u) 1 x := hasDerivAt_id x
  have hneg : HasDerivAt (fun u : ℝ => -u) (-1) x := by
    simpa using hid.const_mul (-1 : ℝ)
  have hlin : HasDerivAt (fun u : ℝ => -u / ε) (-1 / ε) x := hneg.div_const ε
  have hexp : HasDerivAt (fun u : ℝ => Real.exp (-u / ε))
      (Real.exp (-x / ε) * (-1 / ε)) x := hlin.exp
  have hA : HasDerivAt (fun u : ℝ => (1 + 4 * ε) * Real.exp (-u / ε))
      ((1 + 4 * ε) * (Real.exp (-x / ε) * (-1 / ε))) x := hexp.const_mul _
  have hB : HasDerivAt (fun u : ℝ => u - ε) (1 : ℝ) x := hid.sub_const ε
  have h := hA.add hB
  have hval : (1 + 4 * ε) * (Real.exp (-x / ε) * (-1 / ε)) + 1
      = 1 - (1 + 4 * ε) / ε * Real.exp (-x / ε) := by
    field_simp
    ring
  rw [hval] at h
  have hfun : (fun u : ℝ => exampleSol ε u)
      = fun u => (1 + 4 * ε) * Real.exp (-u / ε) + (u - ε) := by
    funext u
    unfold exampleSol
    ring
  rw [hfun]
  exact h
theorem exampleSol_solves (ε : ℝ) (hε : ε ≠ 0) (x : ℝ) :
    ε * deriv (fun u : ℝ => exampleSol ε u) x = x - exampleSol ε x := by
  rw [(exampleSol_hasDerivAt ε hε x).deriv]
  unfold exampleSol
  field_simp [hε]
  ring
theorem exampleSol_init (ε : ℝ) : exampleSol ε 0 = 1 + 3 * ε := by
  unfold exampleSol
  simp
  ring
theorem exampleSol_isSolution (H ε : ℝ) (hε : ε ≠ 0) :
    IsTikhonovSolution (exampleProblem H) ε (fun x => exampleSol ε x) := by
  refine ⟨?_, ?_, ?_⟩
  · exact fun x _ => (exampleSol_hasDerivAt ε hε x).continuousAt.continuousWithinAt
  · intro x _
    have hval : (exampleProblem H).f (exampleSol ε x) x ε / ε
        = 1 - (1 + 4 * ε) / ε * Real.exp (-x / ε) := by
      simp only [exampleProblem]
      unfold exampleSol
      field_simp [hε]
      ring
    rw [hval]
    exact exampleSol_hasDerivAt ε hε x
  · exact exampleSol_init ε
theorem example_condition2 (H : ℝ) (hH : H ≤ 4) :
    IsStableDegenerateSolution (exampleProblem H) (fun x => x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x _
    simp [exampleProblem]
  · intro x hx
    have h1 : 0 ≤ x := hx.1
    have h2 : x ≤ H := hx.2
    show x ∈ Set.Icc (-1 : ℝ) 4
    exact ⟨by linarith, by linarith⟩
  · intro x _
    have h : HasDerivAt (fun y : ℝ => x - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub x
    have hd : deriv (fun y : ℝ => x - y) x = -1 := h.deriv
    show deriv (fun y : ℝ => x - y) x < 0
    rw [hd]
    norm_num
  · intro x _
    refine ⟨1, one_pos, ?_⟩
    intro y _ hroot
    simp [exampleProblem] at hroot
    linarith
theorem example_condition3 (H : ℝ) :
    InInfluenceDomain (exampleProblem H) (fun x => x) := by
  unfold InInfluenceDomain
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [self_mem_nhdsWithin, hev] with ε hε hε1
  refine ⟨fun ξ => (1 + 3 * ε) * Real.exp (-ξ), ?_, ?_, ?_, ?_⟩
  · intro ξ _
    have hid : HasDerivAt (fun u : ℝ => u) 1 ξ := hasDerivAt_id ξ
    have hneg : HasDerivAt (fun u : ℝ => -u) (-1) ξ := by
      simpa using hid.const_mul (-1 : ℝ)
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (-u))
        (Real.exp (-ξ) * (-1)) ξ := hneg.exp
    have h := hexp.const_mul (1 + 3 * ε)
    have hval : (1 + 3 * ε) * (Real.exp (-ξ) * (-1))
        = -((1 + 3 * ε) * Real.exp (-ξ)) := by ring
    rw [hval] at h
    have hf : (exampleProblem H).f ((fun ξ => (1 + 3 * ε) * Real.exp (-ξ)) ξ) 0 0
        = -((1 + 3 * ε) * Real.exp (-ξ)) := by
      simp [exampleProblem]
    rw [hf]
    exact h
  · simp [exampleProblem]
  · intro ξ hξ
    have hξ0 : 0 ≤ ξ := hξ
    have hε0 : 0 < ε := hε
    have hexp_le : Real.exp (-ξ) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith
    have hexp_pos : 0 < Real.exp (-ξ) := Real.exp_pos _
    have hcoef : 0 < 1 + 3 * ε := by linarith
    have hcoef_le : 1 + 3 * ε ≤ 4 := by linarith
    show (1 + 3 * ε) * Real.exp (-ξ) ∈ Set.Icc (-1 : ℝ) 4
    refine ⟨?_, ?_⟩
    · nlinarith [mul_pos hcoef hexp_pos]
    · nlinarith [mul_le_mul hcoef_le hexp_le hexp_pos.le (by norm_num : (0 : ℝ) ≤ 4)]
  · have h := Real.tendsto_exp_neg_atTop_nhds_zero
    have hmul := h.const_mul (1 + 3 * ε)
    show Tendsto (fun ξ => (1 + 3 * ε) * Real.exp (-ξ)) atTop (𝓝 0)
    simpa using hmul
theorem exampleSol_not_tendsto_zero :
    ¬ Tendsto (fun ε : ℝ => exampleSol ε 0) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  intro hbad
  have hgood : Tendsto (fun ε : ℝ => exampleSol ε 0) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hfun : (fun ε : ℝ => exampleSol ε 0) = fun ε => 1 + 3 * ε := by
      funext ε
      exact exampleSol_init ε
    rw [hfun]
    have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (fun ε : ℝ => (3 : ℝ) * ε) (𝓝[>] (0 : ℝ)) (𝓝 (3 * 0)) :=
      hid.const_mul 3
    have h := (tendsto_const_nhds (x := (1 : ℝ)) (f := 𝓝[>] (0 : ℝ))).add h3
    simpa using h
  have := tendsto_nhds_unique hgood hbad
  norm_num at this
theorem exampleSol_tendsto {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ε : ℝ => exampleSol ε x) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
  have hinv : Tendsto (fun ε : ℝ => ε⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
  have hmul : Tendsto (fun ε : ℝ => x * ε⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    Filter.Tendsto.const_mul_atTop hx hinv
  have hneg : Tendsto (fun ε : ℝ => -x / ε) (𝓝[>] (0 : ℝ)) atBot := by
    have h : Tendsto (fun ε : ℝ => -(x * ε⁻¹)) (𝓝[>] (0 : ℝ)) atBot :=
      Filter.tendsto_neg_atBot_iff.mpr hmul
    simpa [div_eq_mul_inv] using h
  have hexp : Tendsto (fun ε : ℝ => Real.exp (-x / ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hcoef : Tendsto (fun ε : ℝ => 1 + 4 * ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h4 : Tendsto (fun ε : ℝ => (4 : ℝ) * ε) (𝓝[>] (0 : ℝ)) (𝓝 (4 * 0)) :=
      hid.const_mul 4
    have h := (tendsto_const_nhds (x := (1 : ℝ)) (f := 𝓝[>] (0 : ℝ))).add h4
    simpa using h
  have hprod : Tendsto (fun ε : ℝ => (1 + 4 * ε) * Real.exp (-x / ε))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := hcoef.mul hexp
    simpa using h
  have hrest : Tendsto (fun ε : ℝ => x - ε) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have h := (tendsto_const_nhds (x := x) (f := 𝓝[>] (0 : ℝ))).sub hid
    simpa using h
  have hsum : Tendsto (fun ε : ℝ => (1 + 4 * ε) * Real.exp (-x / ε) + (x - ε))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 + x)) := hprod.add hrest
  have hfun : (fun ε : ℝ => exampleSol ε x)
      = fun ε => (1 + 4 * ε) * Real.exp (-x / ε) + (x - ε) := by
    funext ε
    unfold exampleSol
    ring
  rw [hfun]
  simpa using hsum
end DiplomP2
namespace DiplomP2c
open Set Filter
open scoped Topology
theorem tikhonovCondition1_of_contDiff (p : DiplomP2.TikhonovProblem)
    (h : ContDiff ℝ 1 (DiplomP2.tikhonovFunction p)) : DiplomP2.TikhonovCondition1 p :=
  h.contDiffOn
theorem tikhonovCondition1_iff (p : DiplomP2.TikhonovProblem) :
    DiplomP2.TikhonovCondition1 p
      ↔ ContDiffOn ℝ 1 (DiplomP2.tikhonovFunction p) (DiplomP2.tikhonovDomain p) :=
  Iff.rfl
theorem contDiff_exampleFunction (H : ℝ) :
    ContDiff ℝ 1 (DiplomP2.tikhonovFunction (DiplomP2.exampleProblem H)) := by
  have hfun : DiplomP2.tikhonovFunction (DiplomP2.exampleProblem H)
      = fun q : ℝ × ℝ × ℝ => q.2.2 - q.2.1 := rfl
  rw [hfun]
  fun_prop
theorem example_condition1 (H : ℝ) :
    DiplomP2.TikhonovCondition1 (DiplomP2.exampleProblem H) :=
  tikhonovCondition1_of_contDiff _ (contDiff_exampleFunction H)
theorem example_mem_domain (H ε y x : ℝ) :
    (ε, y, x) ∈ DiplomP2.tikhonovDomain (DiplomP2.exampleProblem H)
      ↔ ε ∈ Icc (0 : ℝ) 1 ∧ y ∈ Icc (-1 : ℝ) 4 ∧ x ∈ Icc (0 : ℝ) H :=
  Iff.rfl
theorem example_all_conditions (H : ℝ) (hH : H ≤ 4) :
    DiplomP2.TikhonovCondition1 (DiplomP2.exampleProblem H) ∧
    DiplomP2.IsStableDegenerateSolution (DiplomP2.exampleProblem H) (fun x => x) ∧
    DiplomP2.InInfluenceDomain (DiplomP2.exampleProblem H) (fun x => x) :=
  ⟨example_condition1 H, DiplomP2.example_condition2 H hH, DiplomP2.example_condition3 H⟩
end DiplomP2c
