import SingularPerturbation.Rev127D4Per

set_option autoImplicit false
open Set Filter
open scoped Topology intervalIntegral ContDiff
open DiplomPhysical
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularData

namespace Rev126ReviewPlanD4

variable {P : EquationData} {ε : ℝ} {bm bp cm cp w θ : Function2}

noncomputable def quoF (w θ : Function2) : Function2 := fun x t => w x t / θ x t

noncomputable def quoDX (w θ : Function2) : Function2 :=
  fun x t => (dx w x t * θ x t - w x t * dx θ x t) / (θ x t) ^ 2

noncomputable def quoDXX (w θ : Function2) : Function2 :=
  fun x t =>
    ((dxx w x t * θ x t + dx w x t * dx θ x t
        - (dx w x t * dx θ x t + w x t * dxx θ x t)) * (θ x t) ^ 2
      - (dx w x t * θ x t - w x t * dx θ x t) * (2 * θ x t * dx θ x t))
      / ((θ x t) ^ 2) ^ 2

noncomputable def quoDT (w θ : Function2) : Function2 :=
  fun x t => (dt w x t * θ x t - w x t * dt θ x t) / (θ x t) ^ 2

theorem mem_nhds_slice {S : Set (ℝ × ℝ)} (hS : IsOpen S) {p : ℝ × ℝ} (hp : p ∈ S) :
    {x : ℝ | (x, p.2) ∈ S} ∈ 𝓝 p.1 := by
  have hcont : Continuous fun x : ℝ => (x, p.2) := continuous_id.prodMk continuous_const
  exact (hcont.continuousAt (x := p.1)).preimage_mem_nhds (hS.mem_nhds hp)

theorem quoF_mul (hθ : ∀ x t, θ x t ≠ 0) (x t : ℝ) :
    quoF w θ x t * θ x t = w x t :=
  div_mul_cancel₀ _ (hθ x t)

theorem quoF_dx {S : Set (ℝ × ℝ)} (hw : ParabolicC21On w S) (hθ : ParabolicC21On θ S)
    (hθpos : ∀ p ∈ S, θ p.1 p.2 ≠ 0) {p : ℝ × ℝ} (hp : p ∈ S) :
    HasDerivAt (fun x => quoF w θ x p.2) (quoDX w θ p.1 p.2) p.1 :=
  (hw.has_dx p hp).div (hθ.has_dx p hp) (hθpos p hp)

theorem continuousOn_quoDX {S : Set (ℝ × ℝ)} (hw : ParabolicC21On w S)
    (hθ : ParabolicC21On θ S) (hθpos : ∀ p ∈ S, θ p.1 p.2 ≠ 0) :
    ContinuousOn (fun p : ℝ × ℝ => quoDX w θ p.1 p.2) S := by
  have hnum : ContinuousOn (fun p : ℝ × ℝ => dx w p.1 p.2 * θ p.1 p.2 - w p.1 p.2 * dx θ p.1 p.2) S :=
    (hw.continuous_dx.mul hθ.continuous).sub (hw.continuous.mul hθ.continuous_dx)
  have hden : ContinuousOn (fun p : ℝ × ℝ => (θ p.1 p.2) ^ 2) S :=
    hθ.continuous.pow 2
  have hden' : ∀ p ∈ S, (θ p.1 p.2) ^ 2 ≠ 0 := fun p hp =>
    pow_ne_zero 2 (hθpos p hp)
  exact hnum.div hden hden'

theorem differentiableAt_quoDX {S : Set (ℝ × ℝ)} (hw : ParabolicC21On w S)
    (hθ : ParabolicC21On θ S) (hθpos : ∀ p ∈ S, θ p.1 p.2 ≠ 0) {p : ℝ × ℝ} (hp : p ∈ S) :
    DifferentiableAt ℝ (fun x => quoDX w θ x p.2) p.1 := by
  have hA : HasDerivAt (fun x => dx w x p.2) (dxx w p.1 p.2) p.1 := hw.has_dxx p hp
  have hB : HasDerivAt (fun x => θ x p.2) (dx θ p.1 p.2) p.1 := hθ.has_dx p hp
  have hC : HasDerivAt (fun x => w x p.2) (dx w p.1 p.2) p.1 := hw.has_dx p hp
  have hD : HasDerivAt (fun x => dx θ x p.2) (dxx θ p.1 p.2) p.1 := hθ.has_dxx p hp
  have hnum : HasDerivAt
      (fun x => dx w x p.2 * θ x p.2 - w x p.2 * dx θ x p.2)
      (dxx w p.1 p.2 * θ p.1 p.2 + dx w p.1 p.2 * dx θ p.1 p.2 -
        (dx w p.1 p.2 * dx θ p.1 p.2 + w p.1 p.2 * dxx θ p.1 p.2)) p.1 :=
    (hA.mul hB).sub (hC.mul hD)
  have hden : HasDerivAt (fun x => (θ x p.2) ^ 2) (2 * θ p.1 p.2 * dx θ p.1 p.2) p.1 := by
    have h := hB.pow 2
    have hv : ((2 : ℕ) : ℝ) * θ p.1 p.2 ^ (2 - 1) * dx θ p.1 p.2 = 2 * θ p.1 p.2 * dx θ p.1 p.2 := by
      norm_num
    rw [hv] at h
    exact h
  exact (hnum.div hden (pow_ne_zero 2 (hθpos p hp))).differentiableAt

theorem quoF_hasDerivAt_dxx {S : Set (ℝ × ℝ)} (hS : IsOpen S) (hw : ParabolicC21On w S)
    (hθ : ParabolicC21On θ S) (hθpos : ∀ p ∈ S, θ p.1 p.2 ≠ 0) {p : ℝ × ℝ} (hp : p ∈ S) :
    HasDerivAt (fun x => dx (quoF w θ) x p.2) (dxx (quoF w θ) p.1 p.2) p.1 := by
  have hev : (fun x => dx (quoF w θ) x p.2) =ᶠ[𝓝 p.1] (fun x => quoDX w θ x p.2) := by
    filter_upwards [mem_nhds_slice hS hp] with x hx
    exact (quoF_dx (S := S) hw hθ hθpos hx).deriv
  have hd : dxx (quoF w θ) p.1 p.2 = deriv (fun x => quoDX w θ x p.2) p.1 := hev.deriv_eq
  rw [hd]
  exact (differentiableAt_quoDX hw hθ hθpos hp).hasDerivAt.congr_of_eventuallyEq hev

theorem quoF_dxx_value {S : Set (ℝ × ℝ)} (hS : IsOpen S) (hw : ParabolicC21On w S)
    (hθ : ParabolicC21On θ S) (hθpos : ∀ p ∈ S, θ p.1 p.2 ≠ 0) {p : ℝ × ℝ} (hp : p ∈ S) :
    dxx (quoF w θ) p.1 p.2 = quoDXX w θ p.1 p.2 := by
  have hev : (fun x => dx (quoF w θ) x p.2) =ᶠ[𝓝 p.1] (fun x => quoDX w θ x p.2) := by
    filter_upwards [mem_nhds_slice hS hp] with x hx
    exact (quoF_dx (S := S) hw hθ hθpos hx).deriv
  have hquot : HasDerivAt (fun x => quoDX w θ x p.2) (quoDXX w θ p.1 p.2) p.1 := by
    have hA : HasDerivAt (fun x => dx w x p.2) (dxx w p.1 p.2) p.1 := hw.has_dxx p hp
    have hB : HasDerivAt (fun x => θ x p.2) (dx θ p.1 p.2) p.1 := hθ.has_dx p hp
    have hC : HasDerivAt (fun x => w x p.2) (dx w p.1 p.2) p.1 := hw.has_dx p hp
    have hD : HasDerivAt (fun x => dx θ x p.2) (dxx θ p.1 p.2) p.1 := hθ.has_dxx p hp
    have hnum : HasDerivAt
        (fun x => dx w x p.2 * θ x p.2 - w x p.2 * dx θ x p.2)
        (dxx w p.1 p.2 * θ p.1 p.2 + dx w p.1 p.2 * dx θ p.1 p.2 -
          (dx w p.1 p.2 * dx θ p.1 p.2 + w p.1 p.2 * dxx θ p.1 p.2)) p.1 :=
      (hA.mul hB).sub (hC.mul hD)
    have hden : HasDerivAt (fun x => (θ x p.2) ^ 2) (2 * θ p.1 p.2 * dx θ p.1 p.2) p.1 := by
      have h := hB.pow 2
      have hv : ((2 : ℕ) : ℝ) * θ p.1 p.2 ^ (2 - 1) * dx θ p.1 p.2
          = 2 * θ p.1 p.2 * dx θ p.1 p.2 := by
        norm_num
      rw [hv] at h
      exact h
    exact hnum.div hden (pow_ne_zero 2 (hθpos p hp))
  have h1 : deriv (fun x => quoDX w θ x p.2) p.1 = quoDXX w θ p.1 p.2 := hquot.deriv
  rw [show dxx (quoF w θ) p.1 p.2 = deriv (fun x => dx (quoF w θ) x p.2) p.1 from rfl,
    hev.deriv_eq, h1]

theorem continuousOn_quoDXX {S : Set (ℝ × ℝ)} (hw : ParabolicC21On w S)
    (hθ : ParabolicC21On θ S) (hθpos : ∀ p ∈ S, θ p.1 p.2 ≠ 0) :
    ContinuousOn (fun p : ℝ × ℝ => quoDXX w θ p.1 p.2) S := by
  have hnum : ContinuousOn
      (fun p : ℝ × ℝ => dxx w p.1 p.2 * θ p.1 p.2 + dx w p.1 p.2 * dx θ p.1 p.2 -
        (dx w p.1 p.2 * dx θ p.1 p.2 + w p.1 p.2 * dxx θ p.1 p.2)) S :=
    ((hw.continuous_dxx.mul hθ.continuous).add (hw.continuous_dx.mul hθ.continuous_dx)).sub
      ((hw.continuous_dx.mul hθ.continuous_dx).add (hw.continuous.mul hθ.continuous_dxx))
  have hden : ContinuousOn (fun p : ℝ × ℝ => (θ p.1 p.2) ^ 2) S := hθ.continuous.pow 2
  have hden' : ∀ p ∈ S, (θ p.1 p.2) ^ 2 ≠ 0 := fun p hp => pow_ne_zero 2 (hθpos p hp)
  have h1 := hnum.div hden hden'
  have hnum2 : ContinuousOn
      (fun p : ℝ × ℝ => (dx w p.1 p.2 * θ p.1 p.2 - w p.1 p.2 * dx θ p.1 p.2) *
        (2 * θ p.1 p.2 * dx θ p.1 p.2)) S :=
    ((hw.continuous_dx.mul hθ.continuous).sub (hw.continuous.mul hθ.continuous_dx)).mul
      ((continuousOn_const.mul hθ.continuous).mul hθ.continuous_dx)
  have hden2 : ContinuousOn (fun p : ℝ × ℝ => ((θ p.1 p.2) ^ 2) ^ 2) S :=
    (hθ.continuous.pow 2).pow 2
  have hden2' : ∀ p ∈ S, ((θ p.1 p.2) ^ 2) ^ 2 ≠ 0 := fun p hp =>
    pow_ne_zero 2 (pow_ne_zero 2 (hθpos p hp))
  refine (h1.sub (hnum2.div hden2 hden2')).congr ?_
  intro p hp
  simp only [Pi.sub_apply, Pi.div_apply, quoDXX]
  have hθnz : θ p.1 p.2 ≠ 0 := hθpos p hp
  field_simp

theorem quoF_hasDerivAt_dt {S : Set (ℝ × ℝ)} (hw : ParabolicC21On w S)
    (hθ : ParabolicC21On θ S) (hθpos : ∀ p ∈ S, θ p.1 p.2 ≠ 0) {p : ℝ × ℝ} (hp : p ∈ S) :
    HasDerivAt (fun t => quoF w θ p.1 t) (dt (quoF w θ) p.1 p.2) p.2 := by
  have hquot : HasDerivAt (fun t => quoF w θ p.1 t) (quoDT w θ p.1 p.2) p.2 :=
    (hw.has_dt p hp).div (hθ.has_dt p hp) (hθpos p hp)
  have hd : dt (quoF w θ) p.1 p.2 = quoDT w θ p.1 p.2 := hquot.deriv
  rw [hd]
  exact hquot

theorem continuousOn_quoDT {S : Set (ℝ × ℝ)} (hw : ParabolicC21On w S)
    (hθ : ParabolicC21On θ S) (hθpos : ∀ p ∈ S, θ p.1 p.2 ≠ 0) :
    ContinuousOn (fun p : ℝ × ℝ => quoDT w θ p.1 p.2) S := by
  have hnum : ContinuousOn (fun p : ℝ × ℝ => dt w p.1 p.2 * θ p.1 p.2 - w p.1 p.2 * dt θ p.1 p.2) S :=
    (hw.continuous_dt.mul hθ.continuous).sub (hw.continuous.mul hθ.continuous_dt)
  have hden : ContinuousOn (fun p : ℝ × ℝ => (θ p.1 p.2) ^ 2) S := hθ.continuous.pow 2
  have hden' : ∀ p ∈ S, (θ p.1 p.2) ^ 2 ≠ 0 := fun p hp => pow_ne_zero 2 (hθpos p hp)
  exact hnum.div hden hden'

theorem parabolicC21On_quo {S : Set (ℝ × ℝ)} (hS : IsOpen S) (hw : ParabolicC21On w S)
    (hθ : ParabolicC21On θ S) (hθpos : ∀ p ∈ S, θ p.1 p.2 ≠ 0) :
    ParabolicC21On (quoF w θ) S where
  toSpatialC1On :=
    { continuous := hw.continuous.div hθ.continuous hθpos
      has_dx := fun p hp => by
        have h := quoF_dx hw hθ hθpos hp
        show HasDerivAt (fun x => quoF w θ x p.2) (deriv (fun x => quoF w θ x p.2) p.1) p.1
        rw [h.deriv]; exact h
      continuous_dx :=
        ContinuousOn.congr (continuousOn_quoDX hw hθ hθpos)
          (fun p hp => (quoF_dx (S := S) hw hθ hθpos hp).deriv) }
  has_dxx := fun p hp => quoF_hasDerivAt_dxx hS hw hθ hθpos hp
  has_dt := fun p hp => quoF_hasDerivAt_dt hw hθ hθpos hp
  continuous_dxx :=
    ContinuousOn.congr (continuousOn_quoDXX hw hθ hθpos)
      (fun p hp => quoF_dxx_value hS hw hθ hθpos hp)
  continuous_dt :=
    ContinuousOn.congr (continuousOn_quoDT hw hθ hθpos)
      (fun p hp => ((hw.has_dt p hp).div (hθ.has_dt p hp) (hθpos p hp)).deriv)

end Rev126ReviewPlanD4
