import SingularPerturbation.SecondOrder.NextBlockTarget_SecondOrderBarrier

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.HalfLineResponse
namespace Rev128SecondOrderBarrier
theorem tailFlux_zero (x : ℝ) : tailFlux (fun _ => (0 : ℝ)) x = 0 := by
  simp [tailFlux]
theorem response_zero (b : ℝ → ℝ) (x : ℝ) : response b (fun _ => (0 : ℝ)) 0 x = 0 := by
  simp [response, anti]
theorem homogeneous_zero_of_decay {b bx y v : ℝ → ℝ} {A : ℝ}
    (cap : ∀ z, 0 ≤ z → |b z| ≤ A)
    (db : ∀ z, 0 ≤ z → HasDerivWithinAt b (bx z) (Ici 0) z)
    (dy : ∀ z, 0 ≤ z → HasDerivWithinAt y (v z) (Ici 0) z)
    (dv : ∀ z, 0 ≤ z → HasDerivWithinAt v (bx z * y z + b z * v z) (Ici 0) z)
    (y0 : y 0 = 0) (ly : Tendsto y atTop (𝓝 0)) (lv : Tendsto v atTop (𝓝 0)) :
    ∀ x, 0 ≤ x → y x = 0 ∧ v x = 0 := by
  have key := decaying_response_unique (b := b) (bx := bx) (H := fun _ => (0 : ℝ))
    (y := y) (v := v) (B := 0) (k := 1) (A := A) (d := 0)
    continuousOn_const zero_lt_one (fun z _ => by simp) cap db dy
    (fun z hz => by simpa using dv z hz) y0 ly lv
  intro x hx
  obtain ⟨h1, h2⟩ := key x hx
  have hzero : response b (tailFlux fun _ => (0 : ℝ)) 0 x = 0 := by
    rw [funext tailFlux_zero]
    exact response_zero b x
  refine ⟨?_, ?_⟩
  · rw [h1, hzero]
  · rw [h2, h1, hzero, tailFlux_zero]
    ring
theorem linear_decay_unique {b bx y₁ v₁ y₂ v₂ : ℝ → ℝ} {A : ℝ}
    (cap : ∀ z, 0 ≤ z → |b z| ≤ A)
    (db : ∀ z, 0 ≤ z → HasDerivWithinAt b (bx z) (Ici 0) z)
    (h₁ : ∀ z, 0 ≤ z → HasDerivWithinAt y₁ (v₁ z) (Ici 0) z)
    (h₁' : ∀ z, 0 ≤ z → HasDerivWithinAt v₁ (bx z * y₁ z + b z * v₁ z) (Ici 0) z)
    (h₂ : ∀ z, 0 ≤ z → HasDerivWithinAt y₂ (v₂ z) (Ici 0) z)
    (h₂' : ∀ z, 0 ≤ z → HasDerivWithinAt v₂ (bx z * y₂ z + b z * v₂ z) (Ici 0) z)
    (l₁ : Tendsto y₁ atTop (𝓝 0)) (l₁' : Tendsto v₁ atTop (𝓝 0))
    (l₂ : Tendsto y₂ atTop (𝓝 0)) (l₂' : Tendsto v₂ atTop (𝓝 0))
    (h0 : y₁ 0 = y₂ 0) :
    ∀ x, 0 ≤ x → y₁ x = y₂ x ∧ v₁ x = v₂ x := by
  have hz := homogeneous_zero_of_decay (b := b) (bx := bx)
    (y := fun z => y₁ z - y₂ z) (v := fun z => v₁ z - v₂ z) cap db
    (fun z hz => (h₁ z hz).sub (h₂ z hz))
    (fun z hz => by
      have hsub := (h₁' z hz).sub (h₂' z hz)
      convert hsub using 1
      ring)
    (by simp [h0]) (by simpa using l₁.sub l₂) (by simpa using l₁'.sub l₂')
  intro x hx
  obtain ⟨a1, a2⟩ := hz x hx
  exact ⟨by linarith, by linarith⟩
theorem left_homogeneous_zero_of_decay {a ax Y V : ℝ → ℝ} {A : ℝ}
    (cap : ∀ z, z ≤ 0 → |a z| ≤ A)
    (da : ∀ z, z ≤ 0 → HasDerivWithinAt a (ax z) (Iic 0) z)
    (dY : ∀ z, z ≤ 0 → HasDerivWithinAt Y (V z) (Iic 0) z)
    (dV : ∀ z, z ≤ 0 → HasDerivWithinAt V (ax z * Y z + a z * V z) (Iic 0) z)
    (Y0 : Y 0 = 0) (lY : Tendsto Y atBot (𝓝 0)) (lV : Tendsto V atBot (𝓝 0)) :
    ∀ x, x ≤ 0 → Y x = 0 ∧ V x = 0 := by
  have hm : MapsTo (fun z : ℝ => -z) (Ici 0) (Iic 0) := by
    intro w hw
    exact neg_nonpos.mpr (by simpa using hw)
  have h := homogeneous_zero_of_decay (b := fun z => -a (-z)) (bx := fun z => ax (-z))
    (y := fun z => Y (-z)) (v := fun z => -V (-z)) (A := A)
    (fun z hz => by simpa using cap (-z) (neg_nonpos.mpr hz))
    (fun z hz => by
      have hd := ((da (-z) (neg_nonpos.mpr hz)).comp z
        (hasDerivAt_id z).neg.hasDerivWithinAt hm).neg
      convert hd using 1
      · simp only [Function.comp_def, Pi.neg_def]
      · ring)
    (fun z hz => by
      have hd := (dY (-z) (neg_nonpos.mpr hz)).comp z
        (hasDerivAt_id z).neg.hasDerivWithinAt hm
      convert hd using 1
      · simp only [Function.comp_def]
      · ring)
    (fun z hz => by
      have hd := ((dV (-z) (neg_nonpos.mpr hz)).comp z
        (hasDerivAt_id z).neg.hasDerivWithinAt hm).neg
      convert hd using 1
      · simp only [Function.comp_def, Pi.neg_def]
      · ring)
    (by simpa using Y0)
    (by simpa only [Function.comp_def] using lY.comp tendsto_neg_atTop_atBot)
    (by
      have h' := (lV.comp tendsto_neg_atTop_atBot).neg
      rw [neg_zero] at h'
      simpa only [Function.comp_def, Pi.neg_def] using h')
  intro x hx
  have := h (-x) (neg_nonneg.mpr hx)
  refine ⟨by simpa using this.1, by simpa using this.2⟩
theorem left_linear_decay_unique {a ax Y₁ V₁ Y₂ V₂ : ℝ → ℝ} {A : ℝ}
    (cap : ∀ z, z ≤ 0 → |a z| ≤ A)
    (da : ∀ z, z ≤ 0 → HasDerivWithinAt a (ax z) (Iic 0) z)
    (h₁ : ∀ z, z ≤ 0 → HasDerivWithinAt Y₁ (V₁ z) (Iic 0) z)
    (h₁' : ∀ z, z ≤ 0 → HasDerivWithinAt V₁ (ax z * Y₁ z + a z * V₁ z) (Iic 0) z)
    (h₂ : ∀ z, z ≤ 0 → HasDerivWithinAt Y₂ (V₂ z) (Iic 0) z)
    (h₂' : ∀ z, z ≤ 0 → HasDerivWithinAt V₂ (ax z * Y₂ z + a z * V₂ z) (Iic 0) z)
    (l₁ : Tendsto Y₁ atBot (𝓝 0)) (l₁' : Tendsto V₁ atBot (𝓝 0))
    (l₂ : Tendsto Y₂ atBot (𝓝 0)) (l₂' : Tendsto V₂ atBot (𝓝 0))
    (h0 : Y₁ 0 = Y₂ 0) :
    ∀ x, x ≤ 0 → Y₁ x = Y₂ x ∧ V₁ x = V₂ x := by
  have hm : MapsTo (fun z : ℝ => -z) (Ici 0) (Iic 0) := by
    intro w hw
    exact neg_nonpos.mpr (by simpa using hw)
  have hz := linear_decay_unique (b := fun z => -a (-z)) (bx := fun z => ax (-z))
    (y₁ := fun z => Y₁ (-z)) (v₁ := fun z => -V₁ (-z))
    (y₂ := fun z => Y₂ (-z)) (v₂ := fun z => -V₂ (-z)) (A := A)
    (fun z hz => by simpa using cap (-z) (neg_nonpos.mpr hz))
    (fun z hz => by
      have hd := ((da (-z) (neg_nonpos.mpr hz)).comp z
        (hasDerivAt_id z).neg.hasDerivWithinAt hm).neg
      convert hd using 1
      · simp only [Function.comp_def, Pi.neg_def]
      · ring)
    (fun z hz => by
      have hd := (h₁ (-z) (neg_nonpos.mpr hz)).comp z
        (hasDerivAt_id z).neg.hasDerivWithinAt hm
      convert hd using 1
      · simp only [Function.comp_def]
      · ring)
    (fun z hz => by
      have hd := ((h₁' (-z) (neg_nonpos.mpr hz)).comp z
        (hasDerivAt_id z).neg.hasDerivWithinAt hm).neg
      convert hd using 1
      · simp only [Function.comp_def, Pi.neg_def]
      · ring)
    (fun z hz => by
      have hd := (h₂ (-z) (neg_nonpos.mpr hz)).comp z
        (hasDerivAt_id z).neg.hasDerivWithinAt hm
      convert hd using 1
      · simp only [Function.comp_def]
      · ring)
    (fun z hz => by
      have hd := ((h₂' (-z) (neg_nonpos.mpr hz)).comp z
        (hasDerivAt_id z).neg.hasDerivWithinAt hm).neg
      convert hd using 1
      · simp only [Function.comp_def, Pi.neg_def]
      · ring)
    (by simpa only [Function.comp_def] using l₁.comp tendsto_neg_atTop_atBot)
    (by
      have h' := (l₁'.comp tendsto_neg_atTop_atBot).neg
      rw [neg_zero] at h'
      simpa only [Function.comp_def, Pi.neg_def] using h')
    (by simpa only [Function.comp_def] using l₂.comp tendsto_neg_atTop_atBot)
    (by
      have h' := (l₂'.comp tendsto_neg_atTop_atBot).neg
      rw [neg_zero] at h'
      simpa only [Function.comp_def, Pi.neg_def] using h')
    (by simpa using h0)
  intro x hx
  have := hz (-x) (neg_nonneg.mpr hx)
  refine ⟨by simpa using this.1, by simpa using this.2⟩
end Rev128SecondOrderBarrier
