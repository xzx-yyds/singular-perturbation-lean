import SingularPerturbation.SecondOrder.Rev128SecQ0Reg
import SingularPerturbation.SecondOrder.Rev128SecQ0Smooth

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.JointVariation
open ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {Qm Qp : Field}
theorem family_slice_contDiffWithin {F : ℝ × (ℝ × ℝ) → ℝ} {J : Set ℝ} {T : Set (ℝ × ℝ)}
    {n : ℕ∞ω} {ξ t p : ℝ} (hF : ContDiffWithinAt ℝ n F (J ×ˢ T) (ξ, (t, p)))
    (hp : (t, p) ∈ T) :
    ContDiffWithinAt ℝ n (fun y : ℝ => F (y, (t, p))) J ξ := by
  have hinj : ContDiffWithinAt ℝ n (fun y : ℝ => (y, (t, p))) J ξ := by fun_prop
  exact ContDiffWithinAt.comp (x := ξ) (s := J) (t := J ×ˢ T) hF hinj
    (fun y hy => ⟨hy, hp⟩)
theorem familyXi_contDiffOn {F : ℝ × (ℝ × ℝ) → ℝ} {J : Set ℝ} {T : Set (ℝ × ℝ)}
    (hJu : UniqueDiffOn ℝ J) {n m : ℕ∞ω} (hmn : m + 1 ≤ n)
    (hF : ContDiffOn ℝ n F (J ×ˢ T)) :
    ContDiffOn ℝ m (fun z : ℝ × (ℝ × ℝ) =>
      familyXi J (fun ξ t p => F (ξ, (t, p))) z.1 z.2.1 z.2.2) (J ×ˢ T) := by
  intro z₀ hz₀
  have hF' : ContDiffWithinAt ℝ n
      (Function.uncurry (fun z : ℝ × (ℝ × ℝ) => fun y : ℝ => F (y, z.2)))
      (insert z₀ (J ×ˢ T) ×ˢ J) (z₀, z₀.1) := by
    have hφ : ContDiffWithinAt ℝ n (fun w : (ℝ × (ℝ × ℝ)) × ℝ => (w.2, w.1.2))
        (insert z₀ (J ×ˢ T) ×ˢ J) (z₀, z₀.1) := by fun_prop
    refine ContDiffWithinAt.comp (x := (z₀, z₀.1))
      (s := insert z₀ (J ×ˢ T) ×ˢ J) (t := J ×ˢ T) ?_ hφ ?_
    · exact hF _ hz₀
    · rintro ⟨⟨ξ, t, p⟩, y⟩ ⟨hw, hy⟩
      rcases hw with hw | hw
      · subst hw
        exact ⟨hy, hz₀.2⟩
      · exact ⟨hy, hw.2⟩
  have ht : ∀ᶠ x in 𝓝[insert z₀ (J ×ˢ T)] z₀, UniqueDiffWithinAt ℝ J x.1 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rcases hx with hx | hx
    · rw [hx]
      exact hJu z₀.1 hz₀.1
    · exact hJu x.1 hx.1
  have hgt : J ∈ 𝓝[(fun z : ℝ × (ℝ × ℝ) => z.1) '' (J ×ˢ T)] z₀.1 := by
    refine mem_of_superset self_mem_nhdsWithin ?_
    rintro ξ ⟨z, hz, hξz⟩
    rw [← hξz]
    exact hz.1
  have hfun : ContDiffWithinAt ℝ m (fun z : ℝ × (ℝ × ℝ) =>
      fderivWithin ℝ (fun y : ℝ => F (y, z.2)) J z.1) (J ×ˢ T) z₀ :=
    ContDiffWithinAt.fderivWithin'' (f := fun z : ℝ × (ℝ × ℝ) => fun y : ℝ => F (y, z.2))
      (g := fun z : ℝ × (ℝ × ℝ) => z.1) (s := J ×ˢ T) (t := J) hF' (by fun_prop) ht hmn hgt
  exact (hfun.clm_apply (contDiffWithinAt_const (c := (1 : ℝ)))).congr
    (fun z _ => rfl) rfl
theorem familyClass_of_contDiffOn_two {F : ℝ × (ℝ × ℝ) → ℝ} {J : Set ℝ} {p₀ : ℝ → ℝ}
    {r : ℝ} (hJu : UniqueDiffOn ℝ J)
    (h2 : ContDiffOn ℝ 2 F (J ×ˢ parameterDomain p₀ r)) :
    FamilyClass J p₀ r (fun ξ t p => F (ξ, (t, p))) := by
  have hxixi : ContDiffOn ℝ 0 (fun z : ℝ × (ℝ × ℝ) =>
      familyXiXi J (fun ξ t p => F (ξ, (t, p))) z.1 z.2.1 z.2.2)
      (J ×ˢ parameterDomain p₀ r) :=
    familyXi_contDiffOn (F := fun z : ℝ × (ℝ × ℝ) =>
      familyXi J (fun ξ t p => F (ξ, (t, p))) z.1 z.2.1 z.2.2) hJu
      (n := 1) (m := 0) (by norm_num)
      (familyXi_contDiffOn hJu (n := 2) (m := 1) (by norm_num) h2)
  refine ⟨h2.of_le (by norm_num),
    familyXi_contDiffOn hJu (n := 2) (m := 1) (by norm_num) h2, ?_, ?_,
    hxixi.continuousOn⟩
  · intro ξ t p hξ hp
    have hslice := family_slice_contDiffWithin (hF := h2 _ ⟨hξ, hp⟩) hp
    exact (hslice.differentiableWithinAt (by norm_num)).hasDerivWithinAt
  · intro ξ t p hξ hp
    have hslice := family_slice_contDiffWithin (hF := h2 _ ⟨hξ, hp⟩) hp
    have hder := ContDiffWithinAt.derivWithin hslice hJu (m := 1) (by norm_num) hξ
    exact (hder.differentiableWithinAt (by norm_num)).hasDerivWithinAt
theorem familyXi_const_mul {J : Set ℝ} {Q : Family} {c : ℝ → ℝ} {ξ t p : ℝ}
    (hd : DifferentiableWithinAt ℝ (fun y => Q y t p) J ξ) :
    familyXi J (fun ξ t p => c t * Q ξ t p) ξ t p = c t * familyXi J Q ξ t p :=
  derivWithin_const_mul (c t) hd
theorem familyXiXi_const_mul {J : Set ℝ} {Q : Family} {c : ℝ → ℝ} {ξ t p : ℝ}
    (hξ : ξ ∈ J)
    (hxi : DifferentiableWithinAt ℝ (fun x => familyXi J Q x t p) J ξ)
    (hd : ∀ y ∈ J, DifferentiableWithinAt ℝ (fun z => Q z t p) J y) :
    familyXiXi J (fun ξ t p => c t * Q ξ t p) ξ t p = c t * familyXiXi J Q ξ t p := by
  have hinner : ∀ y ∈ J,
      familyXi J (fun ξ t p => c t * Q ξ t p) y t p = c t * familyXi J Q y t p :=
    fun y hy => familyXi_const_mul (hd := hd y hy)
  show derivWithin (fun y => familyXi J (fun ξ t p => c t * Q ξ t p) y t p) J ξ
      = c t * familyXiXi J Q ξ t p
  rw [derivWithin_congr hinner (hinner ξ hξ)]
  exact derivWithin_const_mul (c t) hxi
theorem familyP_Q0cand_familyClass (i : SecondBarrierInputsSimple P φm φp p₀ E) {r : ℝ}
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t)
    (side : Side) :
    FamilyClass (layerDomain side) p₀ r (fun ξ t p => familyP (Q0cand P φm φp side) ξ t p) := by
  have hJu : UniqueDiffOn ℝ (layerDomain side) := by
    cases side with
    | minus => simpa only [layerDomain] using uniqueDiffOn_Iic (0 : ℝ)
    | plus => simpa only [layerDomain] using uniqueDiffOn_Ici (0 : ℝ)
  exact familyClass_of_contDiffOn_two hJu (familyP_Q0cand_contDiffOn i htube side)
theorem q0cand_familyClass (i : SecondBarrierInputsSimple P φm φp p₀ E) {r : ℝ}
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t)
    (side : Side) :
    FamilyClass (layerDomain side) p₀ r (q0cand P φm φp E side) := by
  set J : Set ℝ := layerDomain side with hJ
  set c : ℝ → ℝ := fun t => -muSide P φm φp E side (P.x0 t) t with hc
  set Q : Family := fun ξ t p => familyP (Q0cand P φm φp side) ξ t p with hQ
  have hfam : q0cand P φm φp E side = fun ξ t p => c t * Q ξ t p := rfl
  rw [hfam]
  have hcS : ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) => c z.2.1)
      (J ×ˢ parameterDomain p₀ r) :=
    (muTrace_contDiff i side).neg.contDiffOn.comp (by fun_prop) (fun z _ => mem_univ z.2.1)
  have hQclass : FamilyClass J p₀ r Q := familyP_Q0cand_familyClass i htube side
  have hdQ : ∀ (t p : ℝ), |p - p₀ t| < r → ∀ y ∈ J,
      DifferentiableWithinAt ℝ (fun z => Q z t p) J y :=
    fun t p hp y hy => (hQclass.has_xi y t p hy hp).differentiableWithinAt
  have hxiQ : ∀ (t p : ℝ), |p - p₀ t| < r → ∀ y ∈ J,
      DifferentiableWithinAt ℝ (fun x => familyXi J Q x t p) J y :=
    fun t p hp y hy => (hQclass.has_xixi y t p hy hp).differentiableWithinAt
  refine ⟨hcS.mul hQclass.joint_c1, ?_, ?_, ?_, ?_⟩
  · refine (hcS.mul hQclass.xi_c1).congr (fun z hz => ?_)
    exact familyXi_const_mul (hd := hdQ z.2.1 z.2.2 hz.2 z.1 hz.1)
  · intro ξ t p hξ hp
    have h1 := hQclass.has_xi ξ t p hξ hp
    rw [familyXi_const_mul (hd := h1.differentiableWithinAt)]
    exact HasDerivWithinAt.const_mul (c t) h1
  · intro ξ t p hξ hp
    have h1 := hQclass.has_xixi ξ t p hξ hp
    have hinner : ∀ y ∈ J,
        familyXi J (fun ξ t p => c t * Q ξ t p) y t p = c t * familyXi J Q y t p :=
      fun y hy => familyXi_const_mul (hd := hdQ t p hp y hy)
    rw [familyXiXi_const_mul (c := c) hξ (hxiQ t p hp ξ hξ) (hdQ t p hp)]
    exact (HasDerivWithinAt.const_mul (c t) h1).congr hinner (hinner ξ hξ)
  · refine (hcS.continuousOn.mul hQclass.continuous_xixi).congr (fun z hz => ?_)
    exact familyXiXi_const_mul (c := c) hz.1 (hxiQ z.2.1 z.2.2 hz.2 z.1 hz.1)
      (hdQ z.2.1 z.2.2 hz.2)
end Rev128SecondOrderBarrier
