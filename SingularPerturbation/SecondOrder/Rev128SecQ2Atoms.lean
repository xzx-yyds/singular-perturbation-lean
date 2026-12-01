import SingularPerturbation.SecondOrder.Rev128SecQ2DiffBound

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.SideJets
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {side : Side} {r : ℝ}
variable {J : Set ℝ}
structure PB (p₀ : ℝ → ℝ) (r : ℝ) (J : Set ℝ) (f : ℝ × (ℝ × ℝ) → ℝ) (C : ℝ) (m : ℕ) (k : ℝ) :
    Prop where
  Cnn : 0 ≤ C
  le : ∀ z ∈ J ×ˢ parameterDomain p₀ r, |f z| ≤ C * (1 + |z.1|) ^ m * Real.exp (-k * |z.1|)
theorem PB.mono_k {J : Set ℝ} {f : ℝ × (ℝ × ℝ) → ℝ} {C k k' : ℝ} {m : ℕ}
    (h : PB p₀ r J f C m k) (hkk : k' ≤ k) : PB p₀ r J f C m k' := by
  refine ⟨h.Cnn, fun z hz => (h.le z hz).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg h.Cnn (by positivity))
  refine Real.exp_le_exp.mpr ?_
  nlinarith [abs_nonneg z.1]
theorem PB.mono_m {J : Set ℝ} {f : ℝ × (ℝ × ℝ) → ℝ} {C : ℝ} {m m' : ℕ} {k : ℝ}
    (h : PB p₀ r J f C m k) (hmm : m ≤ m') : PB p₀ r J f C m' k := by
  refine ⟨h.Cnn, fun z hz => (h.le z hz).trans ?_⟩
  have hP : (1 : ℝ) ≤ 1 + |z.1| := by linarith [abs_nonneg z.1]
  have hp : (1 + |z.1|) ^ m ≤ (1 + |z.1|) ^ m' := pow_le_pow_right₀ hP hmm
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp h.Cnn) (Real.exp_pos _).le
theorem PB.mono_C {J : Set ℝ} {f : ℝ × (ℝ × ℝ) → ℝ} {C C' : ℝ} {m : ℕ} {k : ℝ}
    (h : PB p₀ r J f C m k) (hC : C ≤ C') : PB p₀ r J f C' m k := by
  refine ⟨h.Cnn.trans hC, fun z hz => (h.le z hz).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_right hC (by positivity)
theorem PB.add {J : Set ℝ} {f g : ℝ × (ℝ × ℝ) → ℝ} {C D k₁ k₂ : ℝ} {m₁ m₂ : ℕ}
    (hf : PB p₀ r J f C m₁ k₁) (hg : PB p₀ r J g D m₂ k₂) :
    PB p₀ r J (fun z => f z + g z) (C + D) (max m₁ m₂) (min k₁ k₂) := by
  refine ⟨add_nonneg hf.Cnn hg.Cnn, fun z hz => ?_⟩
  have h1 := (hf.mono_m (le_max_left m₁ m₂)).mono_k (min_le_left k₁ k₂) |>.le z hz
  have h2 := (hg.mono_m (le_max_right m₁ m₂)).mono_k (min_le_right k₁ k₂) |>.le z hz
  refine (abs_add_le _ _).trans ?_
  have hsum : C * (1 + |z.1|) ^ max m₁ m₂ * Real.exp (-min k₁ k₂ * |z.1|)
      + D * (1 + |z.1|) ^ max m₁ m₂ * Real.exp (-min k₁ k₂ * |z.1|)
      = (C + D) * (1 + |z.1|) ^ max m₁ m₂ * Real.exp (-min k₁ k₂ * |z.1|) := by ring
  linarith [h1, h2, hsum]
theorem PB.neg {J : Set ℝ} {f : ℝ × (ℝ × ℝ) → ℝ} {C : ℝ} {m : ℕ} {k : ℝ}
    (h : PB p₀ r J f C m k) : PB p₀ r J (fun z => -f z) C m k := by
  refine ⟨h.Cnn, fun z hz => ?_⟩
  simpa only [abs_neg] using h.le z hz
theorem PB.sub {J : Set ℝ} {f g : ℝ × (ℝ × ℝ) → ℝ} {C D k₁ k₂ : ℝ} {m₁ m₂ : ℕ}
    (hf : PB p₀ r J f C m₁ k₁) (hg : PB p₀ r J g D m₂ k₂) :
    PB p₀ r J (fun z => f z - g z) (C + D) (max m₁ m₂) (min k₁ k₂) := by
  have h := hf.add hg.neg
  simpa only [sub_eq_add_neg] using h
theorem PB.const_mul {J : Set ℝ} {f : ℝ × (ℝ × ℝ) → ℝ} {C c : ℝ} {m : ℕ} {k : ℝ}
    (h : PB p₀ r J f C m k) : PB p₀ r J (fun z => c * f z) (|c| * C) m k := by
  refine ⟨mul_nonneg (abs_nonneg c) h.Cnn, fun z hz => ?_⟩
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (h.le z hz) (abs_nonneg c)).trans (le_of_eq ?_)
  ring
theorem PB.mul {J : Set ℝ} {f g : ℝ × (ℝ × ℝ) → ℝ} {C D k₁ k₂ k : ℝ} {m₁ m₂ : ℕ}
    (hf : PB p₀ r J f C m₁ k₁) (hg : PB p₀ r J g D m₂ k₂) (hk : k ≤ k₁ + k₂) :
    PB p₀ r J (fun z => f z * g z) (C * D) (m₁ + m₂) k := by
  refine ⟨mul_nonneg hf.Cnn hg.Cnn, fun z hz => ?_⟩
  have h1 := hf.le z hz
  have h2 := hg.le z hz
  rw [abs_mul]
  have hP : (1 + |z.1|) ^ (m₁ + m₂) = (1 + |z.1|) ^ m₁ * (1 + |z.1|) ^ m₂ := pow_add _ _ _
  have hexp : Real.exp (-k₁ * |z.1|) * Real.exp (-k₂ * |z.1|) ≤ Real.exp (-k * |z.1|) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [abs_nonneg z.1]
  have hprod : |f z| * |g z|
      ≤ (C * D) * ((1 + |z.1|) ^ m₁ * (1 + |z.1|) ^ m₂)
          * (Real.exp (-k₁ * |z.1|) * Real.exp (-k₂ * |z.1|)) := by
    have hstep := mul_le_mul h1 h2 (abs_nonneg (g z))
      (mul_nonneg (mul_nonneg hf.Cnn (by positivity)) (Real.exp_pos _).le)
    calc |f z| * |g z|
        ≤ (C * (1 + |z.1|) ^ m₁ * Real.exp (-k₁ * |z.1|))
            * (D * (1 + |z.1|) ^ m₂ * Real.exp (-k₂ * |z.1|)) := hstep
      _ = (C * D) * ((1 + |z.1|) ^ m₁ * (1 + |z.1|) ^ m₂)
            * (Real.exp (-k₁ * |z.1|) * Real.exp (-k₂ * |z.1|)) := by ring
  refine hprod.trans ?_
  rw [hP]
  exact mul_le_mul_of_nonneg_left hexp (mul_nonneg (mul_nonneg hf.Cnn hg.Cnn) (by positivity))
theorem PB.zero {J : Set ℝ} (m : ℕ) (k : ℝ) : PB p₀ r J (fun _ => 0) 0 m k := by
  refine ⟨le_rfl, fun z hz => ?_⟩
  simp
structure Atom (p₀ : ℝ → ℝ) (r : ℝ) (J : Set ℝ) where
  f : ℝ × (ℝ × ℝ) → ℝ
  dt : ℝ × (ℝ × ℝ) → ℝ
  dp : ℝ × (ℝ × ℝ) → ℝ
  has_t : ∀ z ∈ J ×ˢ parameterDomain p₀ r, HasDerivAt (fun s => f (z.1, (s, z.2.2))) (dt z) z.2.1
  has_p : ∀ z ∈ J ×ˢ parameterDomain p₀ r, HasDerivAt (fun s => f (z.1, (z.2.1, s))) (dp z) z.2.2
  C : ℝ
  D : ℝ
  m : ℕ
  k : ℝ
  bf : PB p₀ r J f C m k
  bt : PB p₀ r J dt D m k
  bp : PB p₀ r J dp D m k
namespace Atom
noncomputable def add {A B : Atom p₀ r J} :
    Atom p₀ r J :=
  { f := fun z => A.f z + B.f z
    dt := fun z => A.dt z + B.dt z
    dp := fun z => A.dp z + B.dp z
    has_t := fun z hz => (A.has_t z hz).add (B.has_t z hz)
    has_p := fun z hz => (A.has_p z hz).add (B.has_p z hz)
    C := A.C + B.C, D := A.D + B.D, m := max A.m B.m, k := min A.k B.k
    bf := A.bf.add B.bf, bt := A.bt.add B.bt, bp := A.bp.add B.bp }
noncomputable def neg {A : Atom p₀ r J} : Atom p₀ r J :=
  { f := fun z => -A.f z
    dt := fun z => -A.dt z
    dp := fun z => -A.dp z
    has_t := fun z hz => (A.has_t z hz).neg
    has_p := fun z hz => (A.has_p z hz).neg
    C := A.C, D := A.D, m := A.m, k := A.k
    bf := A.bf.neg, bt := A.bt.neg, bp := A.bp.neg }
noncomputable def sub {A B : Atom p₀ r J} : Atom p₀ r J :=
  { f := fun z => A.f z - B.f z
    dt := fun z => A.dt z - B.dt z
    dp := fun z => A.dp z - B.dp z
    has_t := fun z hz => (A.has_t z hz).sub (B.has_t z hz)
    has_p := fun z hz => (A.has_p z hz).sub (B.has_p z hz)
    C := A.C + B.C, D := A.D + B.D, m := max A.m B.m, k := min A.k B.k
    bf := A.bf.sub B.bf, bt := A.bt.sub B.bt, bp := A.bp.sub B.bp }
noncomputable def mul {A B : Atom p₀ r J} (hk : min A.k B.k ≤ A.k + B.k) : Atom p₀ r J :=
  { f := fun z => A.f z * B.f z
    dt := fun z => A.dt z * B.f z + A.f z * B.dt z
    dp := fun z => A.dp z * B.f z + A.f z * B.dp z
    has_t := fun z hz => (A.has_t z hz).mul (B.has_t z hz)
    has_p := fun z hz => (A.has_p z hz).mul (B.has_p z hz)
    C := A.C * B.C, D := A.D * B.C + A.C * B.D, m := A.m + B.m, k := min A.k B.k
    bf := (A.bf.mul B.bf hk)
    bt := by
      simpa only [max_self, min_self] using (A.bt.mul B.bf hk).add (A.bf.mul B.bt hk)
    bp := by
      simpa only [max_self, min_self] using (A.bp.mul B.bf hk).add (A.bf.mul B.bp hk) }
noncomputable def const_mul {A : Atom p₀ r J} (c : ℝ) : Atom p₀ r J :=
  { f := fun z => c * A.f z
    dt := fun z => c * A.dt z
    dp := fun z => c * A.dp z
    has_t := fun z hz => (A.has_t z hz).const_mul c
    has_p := fun z hz => (A.has_p z hz).const_mul c
    C := |c| * A.C, D := |c| * A.D, m := A.m, k := A.k
    bf := A.bf.const_mul, bt := A.bt.const_mul, bp := A.bp.const_mul }
end Atom
theorem tlift_bound {g : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hg : ContDiff ℝ 1 g)
    (hper : Function.Periodic g T) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ t, |g t| ≤ M) ∧ (∀ t, |deriv g t| ≤ M) := by
  obtain ⟨M₁, hM₁, hb₁⟩ := exists_abs_bound hT hg.continuous hper
  have hderiv : Continuous (deriv g) := hg.continuous_deriv le_rfl
  obtain ⟨M₂, hM₂, hb₂⟩ := exists_abs_bound hT hderiv
    (DiplomPhysical.Pullback.LayerForcing.period_deriv hper)
  refine ⟨max M₁ M₂, le_trans hM₁ (le_max_left _ _), fun t => (hb₁ t).trans (le_max_left _ _),
    fun t => (hb₂ t).trans (le_max_right _ _)⟩
noncomputable def tAtom {J : Set ℝ} {g : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hg : ContDiff ℝ 1 g)
    (hval : ∀ t, |g t| ≤ M) (hdval : ∀ t, |deriv g t| ≤ M) : Atom p₀ r J where
  f := fun z => g z.2.1
  dt := fun z => deriv g z.2.1
  dp := fun _ => 0
  has_t := fun z _ => (hg.differentiable (by norm_num)).differentiableAt.hasDerivAt
  has_p := fun z _ => hasDerivAt_const z.2.2 (g z.2.1)
  C := M
  D := M
  m := 0
  k := 0
  bf := ⟨hM, fun z _ => by simpa using hval z.2.1⟩
  bt := ⟨hM, fun z _ => by simpa using hdval z.2.1⟩
  bp := ⟨hM, fun z _ => by simpa using hM⟩
theorem tAtom_f {J : Set ℝ} {g : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hg : ContDiff ℝ 1 g)
    (hval : ∀ t, |g t| ≤ M) (hdval : ∀ t, |deriv g t| ≤ M) :
    (tAtom (p₀ := p₀) (r := r) (J := J) hM hg hval hdval).f = fun z => g z.2.1 := rfl
theorem tAtom_dt {J : Set ℝ} {g : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hg : ContDiff ℝ 1 g)
    (hval : ∀ t, |g t| ≤ M) (hdval : ∀ t, |deriv g t| ≤ M) :
    (tAtom (p₀ := p₀) (r := r) (J := J) hM hg hval hdval).dt = fun z => deriv g z.2.1 := rfl
noncomputable def tAtomOf {J : Set ℝ} {g : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hg : ContDiff ℝ 1 g)
    (hper : Function.Periodic g T) : Atom p₀ r J :=
  let h := tlift_bound hT hg hper
  tAtom h.choose_spec.1 hg h.choose_spec.2.1 h.choose_spec.2.2
theorem tAtomOf_f {J : Set ℝ} {g : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hg : ContDiff ℝ 1 g)
    (hper : Function.Periodic g T) :
    (tAtomOf (p₀ := p₀) (r := r) (J := J) hT hg hper).f = fun z => g z.2.1 := rfl
noncomputable def hAtom (i : SecondBarrierInputsSimple P φm φp p₀ E) : Atom p₀ r (layerDomain side) :=
  tAtomOf i.toInputs.h.geometry.period_pos (contDiff_hTrace (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) (side := side) i)
    (fun t => hTrace_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i t)
theorem hAtom_f (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    (hAtom (P := P) (φm := φm) (φp := φp) (E := E) (side := side) (p₀ := p₀) (r := r) i).f
      = fun z => hTrace P φm φp side z.2.1 := rfl
noncomputable def wAtom (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    Atom p₀ r (layerDomain side) :=
  tAtomOf i.toInputs.h.geometry.period_pos (contDiff_wTrace (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) (side := side) i)
    (fun t => wTrace_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i t)
theorem wAtom_f (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    (wAtom (P := P) (φm := φm) (φp := φp) (E := E) (side := side) (p₀ := p₀) (r := r) i).f
      = fun z => wTrace P φm φp E side z.2.1 := rfl
noncomputable def vAtom (i : SecondBarrierInputsSimple P φm φp p₀ E) {D : Pieces}
    (hO : ContDiffOn ℝ 1 (Function.uncurry (D.outer2 side)) (sideDomain P side))
    (hO2per : ∀ t, D.outer2 side (P.x0 (t + P.T)) (t + P.T) = D.outer2 side (P.x0 t) t) :
    Atom p₀ r (layerDomain side) :=
  tAtomOf i.toInputs.h.geometry.period_pos
    (contDiff_vTrace (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i hO)
    (fun t => vf_periodic (P := P) (D := D) hO2per (0, (t, 0)))
theorem vAtom_f (i : SecondBarrierInputsSimple P φm φp p₀ E) {D : Pieces}
    (hO : ContDiffOn ℝ 1 (Function.uncurry (D.outer2 side)) (sideDomain P side))
    (hO2per : ∀ t, D.outer2 side (P.x0 (t + P.T)) (t + P.T) = D.outer2 side (P.x0 t) t) :
    (vAtom (P := P) (φm := φm) (φp := φp) (E := E) (side := side) (p₀ := p₀) (r := r) (D := D) i
      hO hO2per).f = fun z => vTrace P D side z.2.1 := rfl
noncomputable def cAtom (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    Atom p₀ r (layerDomain side) :=
  tAtomOf i.toInputs.h.geometry.period_pos
    ((i.toInputs.hx.deriv' (n := 2)).of_le (m := 1) (by norm_num))
    (fun t => cf_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i (0, (t, 0)))
noncomputable def rAtom {hp0 : ContDiff ℝ 3 p₀} {hp0per : Function.Periodic p₀ P.T}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) : Atom p₀ r (layerDomain side) :=
  tAtomOf i.toInputs.h.geometry.period_pos ((hp0.deriv' (n := 2)).of_le (m := 1) (by norm_num))
    (fun t => rhof_periodic (P := P) (p₀ := p₀) (hp0per := hp0per) (0, (t, 0)))
end Rev128SecondOrderBarrier
