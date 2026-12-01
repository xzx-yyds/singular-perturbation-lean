import SingularPerturbation.Archive.Matching

open Set Filter
open scoped Topology ContDiff
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.WeightedSource
open DiplomPhysical.Pullback.LayerForcing
open DiplomPhysical.Pullback.JointCThree
open DiplomPhysical.Pullback.InterfaceJets
open DiplomPhysical.Pullback.HalfDecay
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.FiniteLayerTime
namespace DiplomPhysical.Pullback.ProtoR6
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem coeff_along_hasDerivAt (i : Inputs P φm φp p₀ E) {A : ℝ → ℝ → ℝ → ℝ → ℝ}
    {D : Set (ℝ × ℝ)} (hA : ContDiffOn ℝ 2 (full A) (box P.stateLo P.stateHi E D))
    {u : ℝ → ℝ} {u' : ℝ} (hu : HasDerivAt u u' t)
    (hpt : ∀ s, (((u s), P.x0 s, s), (0 : ℝ)) ∈ box P.stateLo P.stateHi E D) :
    HasDerivAt (fun s => full A (((u s), P.x0 s, s), (0 : ℝ)))
      (direction (box P.stateLo P.stateHi E D) (full A)
        (((u'), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))
        (((u t), P.x0 t, t), (0 : ℝ))) t := by
  let γ : ℝ → BoxPoint := fun s => (((u s), P.x0 s, s), (0 : ℝ))
  have hx' : HasDerivAt P.x0 (deriv P.x0 t) t :=
    (i.hx.differentiable (by norm_num : (3 : ℕ∞ω) ≠ 0)).differentiableAt.hasDerivAt
  have hγ : HasDerivAt γ (((u'), deriv P.x0 t, (1 : ℝ)), (0 : ℝ)) t :=
    ((hu.prodMk (hx'.prodMk (hasDerivAt_id t))).prodMk (hasDerivAt_const t 0))
  have hf : ContDiffOn ℝ 1 (full A) (box P.stateLo P.stateHi E D) := hA.of_le (by norm_num)
  let L := fderivWithin ℝ (full A) (box P.stateLo P.stateHi E D) (γ t)
  have H : HasFDerivWithinAt (full A) L (box P.stateLo P.stateHi E D) (γ t) :=
    (hf.differentiableOn one_ne_zero _ (hpt t)).hasFDerivWithinAt
  have c := H.comp_hasDerivAt t hγ (Filter.Eventually.of_forall hpt)
  simpa only [direction, L, Function.comp_def, full, γ] using c
theorem delta_hasDerivAt (i : Inputs P φm φp p₀ E) (_q : Fixed P φm φp p₀ Qm Qp)
    {A : ℝ → ℝ → ℝ → ℝ → ℝ} {φ Q : ℝ → ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hA : ContDiffOn ℝ 2 (full A) (box P.stateLo P.stateHi E D))
    (he : ContDiff ℝ 3 (fun t => φ (P.x0 t) t))
    (hQ : HasDerivAt (fun s => Q ξ s) (deriv (Q ξ) t) t)
    (hptu : ∀ s, (((φ (P.x0 s) s + Q ξ s), P.x0 s, s), (0 : ℝ)) ∈
      box P.stateLo P.stateHi E D)
    (hpte : ∀ s, (((φ (P.x0 s) s), P.x0 s, s), (0 : ℝ)) ∈ box P.stateLo P.stateHi E D) :
    HasDerivAt (fun s => full A (((φ (P.x0 s) s + Q ξ s), P.x0 s, s), (0 : ℝ))
        - full A (((φ (P.x0 s) s), P.x0 s, s), (0 : ℝ)))
      (direction (box P.stateLo P.stateHi E D) (full A)
          (((deriv (fun s => φ (P.x0 s) s) t + deriv (Q ξ) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))
          (((φ (P.x0 t) t + Q ξ t), P.x0 t, t), (0 : ℝ))
        - direction (box P.stateLo P.stateHi E D) (full A)
          (((deriv (fun s => φ (P.x0 s) s) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))
          (((φ (P.x0 t) t), P.x0 t, t), (0 : ℝ))) t := by
  have hasE : HasDerivAt (fun s => φ (P.x0 s) s) (deriv (fun s => φ (P.x0 s) s) t) t :=
    (he.differentiable (by norm_num : (3 : ℕ∞ω) ≠ 0)).differentiableAt.hasDerivAt
  have h1 := coeff_along_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    (A := A) (D := D) i hA (t := t) (u := fun s => φ (P.x0 s) s + Q ξ s) (hasE.add hQ) hptu
  have h2 := coeff_along_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    (A := A) (D := D) i hA (t := t) (u := fun s => φ (P.x0 s) s) hasE hpte
  exact h1.sub h2
theorem deltaA_left_hasDerivAt (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (ξ t : ℝ) (hξ : ξ ≤ 0) :
    HasDerivAt (fun s => P.Am (φm (P.x0 s) s + Qm ξ s) (P.x0 s) s 0
        - P.Am (φm (P.x0 s) s) (P.x0 s) s 0)
      (direction (box P.stateLo P.stateHi E (leftClosed P.x0)) (full P.Am)
          (((deriv (fun s => φm (P.x0 s) s) t + deriv (Qm ξ) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))
          (((φm (P.x0 t) t + Qm ξ t), P.x0 t, t), (0 : ℝ))
        - direction (box P.stateLo P.stateHi E (leftClosed P.x0)) (full P.Am)
          (((deriv (fun s => φm (P.x0 s) s) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))
          (((φm (P.x0 t) t), P.x0 t, t), (0 : ℝ))) t := by
  have he : ContDiff ℝ 3 (fun t => φm (P.x0 t) t) := left_trace_c3 i.h i.hx i.sAm i.sfm i.hum
  have seg := physical_segments_c1 i.h i.hx i.sAm i.sfm i.hum i.sAp i.sfp i.hup i.ip.1 i.ip.2 i.tr q.L q.R
  have hQ : HasDerivAt (fun s => Qm ξ s) (deriv (Qm ξ) t) t :=
    ((endpoint_time_c1 (seg.1 ξ hξ)).differentiable (by norm_num : (1 : ℕ∞ω) ≠ 0)).differentiableAt.hasDerivAt
  have hptu : ∀ s, (((φm (P.x0 s) s + Qm ξ s), P.x0 s, s), (0 : ℝ)) ∈
      box P.stateLo P.stateHi E (leftClosed P.x0) := by
    intro s
    have hlo : P.stateLo ≤ φm (P.x0 s) s :=
      (i.h.range_m (P.x0 s, s) ⟨(i.h.geometry.interface_inside s).1.le, le_rfl⟩).1
    have hhi : φp (P.x0 s) s ≤ P.stateHi :=
      (i.h.range_p (P.x0 s, s) ⟨le_rfl, (i.h.geometry.interface_inside s).2.le⟩).2
    obtain ⟨lo, up⟩ := (q.L s).amplitude ξ hξ
    exact ⟨⟨⟨by linarith only [hlo, lo], by linarith only [up, (i.tr.in_interval s).2, hhi]⟩,
      (i.h.geometry.interface_inside s).1.le, le_rfl⟩, le_rfl, i.hE.le⟩
  have hpte : ∀ s, (((φm (P.x0 s) s), P.x0 s, s), (0 : ℝ)) ∈
      box P.stateLo P.stateHi E (leftClosed P.x0) := by
    intro s
    have hy : φm (P.x0 s) s ∈ Icc P.stateLo P.stateHi :=
      i.h.range_m (P.x0 s, s) ⟨(i.h.geometry.interface_inside s).1.le, le_rfl⟩
    exact ⟨⟨hy, (i.h.geometry.interface_inside s).1.le, le_rfl⟩, le_rfl, i.hE.le⟩
  have h := delta_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    (A := P.Am) (φ := φm) (Q := Qm) (D := leftClosed P.x0) i q i.hAm he hQ hptu hpte (ξ := ξ) (t := t)
  simpa only [full] using h
theorem deltaF_left_hasDerivAt (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (ξ t : ℝ) (hξ : ξ ≤ 0) :
    HasDerivAt (fun s => P.fm (φm (P.x0 s) s + Qm ξ s) (P.x0 s) s 0
        - P.fm (φm (P.x0 s) s) (P.x0 s) s 0)
      (direction (box P.stateLo P.stateHi E (leftClosed P.x0)) (full P.fm)
          (((deriv (fun s => φm (P.x0 s) s) t + deriv (Qm ξ) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))
          (((φm (P.x0 t) t + Qm ξ t), P.x0 t, t), (0 : ℝ))
        - direction (box P.stateLo P.stateHi E (leftClosed P.x0)) (full P.fm)
          (((deriv (fun s => φm (P.x0 s) s) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))
          (((φm (P.x0 t) t), P.x0 t, t), (0 : ℝ))) t := by
  have he : ContDiff ℝ 3 (fun t => φm (P.x0 t) t) := left_trace_c3 i.h i.hx i.sAm i.sfm i.hum
  have seg := physical_segments_c1 i.h i.hx i.sAm i.sfm i.hum i.sAp i.sfp i.hup i.ip.1 i.ip.2 i.tr q.L q.R
  have hQ : HasDerivAt (fun s => Qm ξ s) (deriv (Qm ξ) t) t :=
    ((endpoint_time_c1 (seg.1 ξ hξ)).differentiable (by norm_num : (1 : ℕ∞ω) ≠ 0)).differentiableAt.hasDerivAt
  have hptu : ∀ s, (((φm (P.x0 s) s + Qm ξ s), P.x0 s, s), (0 : ℝ)) ∈
      box P.stateLo P.stateHi E (leftClosed P.x0) := by
    intro s
    have hlo : P.stateLo ≤ φm (P.x0 s) s :=
      (i.h.range_m (P.x0 s, s) ⟨(i.h.geometry.interface_inside s).1.le, le_rfl⟩).1
    have hhi : φp (P.x0 s) s ≤ P.stateHi :=
      (i.h.range_p (P.x0 s, s) ⟨le_rfl, (i.h.geometry.interface_inside s).2.le⟩).2
    obtain ⟨lo, up⟩ := (q.L s).amplitude ξ hξ
    exact ⟨⟨⟨by linarith only [hlo, lo], by linarith only [up, (i.tr.in_interval s).2, hhi]⟩,
      (i.h.geometry.interface_inside s).1.le, le_rfl⟩, le_rfl, i.hE.le⟩
  have hpte : ∀ s, (((φm (P.x0 s) s), P.x0 s, s), (0 : ℝ)) ∈
      box P.stateLo P.stateHi E (leftClosed P.x0) := by
    intro s
    have hy : φm (P.x0 s) s ∈ Icc P.stateLo P.stateHi :=
      i.h.range_m (P.x0 s, s) ⟨(i.h.geometry.interface_inside s).1.le, le_rfl⟩
    exact ⟨⟨hy, (i.h.geometry.interface_inside s).1.le, le_rfl⟩, le_rfl, i.hE.le⟩
  have h := delta_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    (A := P.fm) (φ := φm) (Q := Qm) (D := leftClosed P.x0) i q i.hfm he hQ hptu hpte (ξ := ξ) (t := t)
  simpa only [full] using h
theorem deltaA_right_hasDerivAt (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (ξ t : ℝ) (hξ : 0 ≤ ξ) :
    HasDerivAt (fun s => P.Ap (φp (P.x0 s) s + Qp ξ s) (P.x0 s) s 0
        - P.Ap (φp (P.x0 s) s) (P.x0 s) s 0)
      (direction (box P.stateLo P.stateHi E (rightClosed P.x0)) (full P.Ap)
          (((deriv (fun s => φp (P.x0 s) s) t + deriv (Qp ξ) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))
          (((φp (P.x0 t) t + Qp ξ t), P.x0 t, t), (0 : ℝ))
        - direction (box P.stateLo P.stateHi E (rightClosed P.x0)) (full P.Ap)
          (((deriv (fun s => φp (P.x0 s) s) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))
          (((φp (P.x0 t) t), P.x0 t, t), (0 : ℝ))) t := by
  have he : ContDiff ℝ 3 (fun t => φp (P.x0 t) t) := right_trace_c3 i.h i.hx i.sAp i.sfp i.hup
  have seg := physical_segments_c1 i.h i.hx i.sAm i.sfm i.hum i.sAp i.sfp i.hup i.ip.1 i.ip.2 i.tr q.L q.R
  have hQ : HasDerivAt (fun s => Qp ξ s) (deriv (Qp ξ) t) t :=
    ((endpoint_time_c1 (seg.2 ξ hξ)).differentiable (by norm_num : (1 : ℕ∞ω) ≠ 0)).differentiableAt.hasDerivAt
  have hptu : ∀ s, (((φp (P.x0 s) s + Qp ξ s), P.x0 s, s), (0 : ℝ)) ∈
      box P.stateLo P.stateHi E (rightClosed P.x0) := by
    intro s
    have hlo : P.stateLo ≤ φm (P.x0 s) s :=
      (i.h.range_m (P.x0 s, s) ⟨(i.h.geometry.interface_inside s).1.le, le_rfl⟩).1
    have hhi : φp (P.x0 s) s ≤ P.stateHi :=
      (i.h.range_p (P.x0 s, s) ⟨le_rfl, (i.h.geometry.interface_inside s).2.le⟩).2
    obtain ⟨lo, up⟩ := (q.R s).amplitude ξ hξ
    exact ⟨⟨⟨by linarith only [lo, (i.tr.in_interval s).1, hlo], by linarith only [up, hhi]⟩,
      le_rfl, (i.h.geometry.interface_inside s).2.le⟩, le_rfl, i.hE.le⟩
  have hpte : ∀ s, (((φp (P.x0 s) s), P.x0 s, s), (0 : ℝ)) ∈
      box P.stateLo P.stateHi E (rightClosed P.x0) := by
    intro s
    have hy : φp (P.x0 s) s ∈ Icc P.stateLo P.stateHi :=
      i.h.range_p (P.x0 s, s) ⟨le_rfl, (i.h.geometry.interface_inside s).2.le⟩
    exact ⟨⟨hy, le_rfl, (i.h.geometry.interface_inside s).2.le⟩, le_rfl, i.hE.le⟩
  have h := delta_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    (A := P.Ap) (φ := φp) (Q := Qp) (D := rightClosed P.x0) i q i.hAp he hQ hptu hpte (ξ := ξ) (t := t)
  simpa only [full] using h
theorem deltaF_right_hasDerivAt (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (ξ t : ℝ) (hξ : 0 ≤ ξ) :
    HasDerivAt (fun s => P.fp (φp (P.x0 s) s + Qp ξ s) (P.x0 s) s 0
        - P.fp (φp (P.x0 s) s) (P.x0 s) s 0)
      (direction (box P.stateLo P.stateHi E (rightClosed P.x0)) (full P.fp)
          (((deriv (fun s => φp (P.x0 s) s) t + deriv (Qp ξ) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))
          (((φp (P.x0 t) t + Qp ξ t), P.x0 t, t), (0 : ℝ))
        - direction (box P.stateLo P.stateHi E (rightClosed P.x0)) (full P.fp)
          (((deriv (fun s => φp (P.x0 s) s) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))
          (((φp (P.x0 t) t), P.x0 t, t), (0 : ℝ))) t := by
  have he : ContDiff ℝ 3 (fun t => φp (P.x0 t) t) := right_trace_c3 i.h i.hx i.sAp i.sfp i.hup
  have seg := physical_segments_c1 i.h i.hx i.sAm i.sfm i.hum i.sAp i.sfp i.hup i.ip.1 i.ip.2 i.tr q.L q.R
  have hQ : HasDerivAt (fun s => Qp ξ s) (deriv (Qp ξ) t) t :=
    ((endpoint_time_c1 (seg.2 ξ hξ)).differentiable (by norm_num : (1 : ℕ∞ω) ≠ 0)).differentiableAt.hasDerivAt
  have hptu : ∀ s, (((φp (P.x0 s) s + Qp ξ s), P.x0 s, s), (0 : ℝ)) ∈
      box P.stateLo P.stateHi E (rightClosed P.x0) := by
    intro s
    have hlo : P.stateLo ≤ φm (P.x0 s) s :=
      (i.h.range_m (P.x0 s, s) ⟨(i.h.geometry.interface_inside s).1.le, le_rfl⟩).1
    have hhi : φp (P.x0 s) s ≤ P.stateHi :=
      (i.h.range_p (P.x0 s, s) ⟨le_rfl, (i.h.geometry.interface_inside s).2.le⟩).2
    obtain ⟨lo, up⟩ := (q.R s).amplitude ξ hξ
    exact ⟨⟨⟨by linarith only [lo, (i.tr.in_interval s).1, hlo], by linarith only [up, hhi]⟩,
      le_rfl, (i.h.geometry.interface_inside s).2.le⟩, le_rfl, i.hE.le⟩
  have hpte : ∀ s, (((φp (P.x0 s) s), P.x0 s, s), (0 : ℝ)) ∈
      box P.stateLo P.stateHi E (rightClosed P.x0) := by
    intro s
    have hy : φp (P.x0 s) s ∈ Icc P.stateLo P.stateHi :=
      i.h.range_p (P.x0 s, s) ⟨le_rfl, (i.h.geometry.interface_inside s).2.le⟩
    exact ⟨⟨hy, le_rfl, (i.h.geometry.interface_inside s).2.le⟩, le_rfl, i.hE.le⟩
  have h := delta_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    (A := P.fp) (φ := φp) (Q := Qp) (D := rightClosed P.x0) i q i.hfp he hQ hptu hpte (ξ := ξ) (t := t)
  simpa only [full] using h
theorem deltaA_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C > 0, ∃ κ > 0, ∀ t ξ,
      (ξ ≤ 0 →
        |P.Am (φm (P.x0 t) t + Qm ξ t) (P.x0 t) t 0
            - P.Am (φm (P.x0 t) t) (P.x0 t) t 0| ≤ C * Real.exp (-κ * |ξ|)) ∧
      (0 ≤ ξ →
        |P.Ap (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t 0
            - P.Ap (φp (P.x0 t) t) (P.x0 t) t 0| ≤ C * Real.exp (-κ * |ξ|)) := by
  have hl := state_interval_nondegenerate i.h
  have h13 : (1 : ℕ∞ω) ≤ 3 := by norm_num
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have hx1 : ContDiff ℝ 1 P.x0 := i.hx.of_le h13
  have hdm : ∀ p : ℝ × ℝ, (p.1, p.2 + P.T) ∈ leftClosed P.x0 ↔ p ∈ leftClosed P.x0 := by
    intro p
    have hp := i.h.geometry.interface_periodic p.2
    simp only [leftClosed, mem_ofPred_eq, hp]
  have hdp : ∀ p : ℝ × ℝ, (p.1, p.2 + P.T) ∈ rightClosed P.x0 ↔ p ∈ rightClosed P.x0 := by
    intro p
    have hp := i.h.geometry.interface_periodic p.2
    simp only [rightClosed, mem_ofPred_eq, hp]
  obtain ⟨Cl, hCl, bl⟩ := slice_bounds (A := P.Am) hl i.hE i.h.geometry.period_pos
    i.hx.continuous i.h.geometry.interface_periodic (uniqueDiff_left i.h.geometry hx1)
    (S := fun t => Icc (-1) (P.x0 t))
    (fun t => ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩)
    (fun t => uniqueDiffOn_Icc (i.h.geometry.interface_inside t).1 (P.x0 t)
      ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩)
    (fun _ _ hz => hz) hdm (i.hAm.of_le h12) i.pAm
  obtain ⟨Cr, hCr, br⟩ := slice_bounds (A := P.Ap) hl i.hE i.h.geometry.period_pos
    i.hx.continuous i.h.geometry.interface_periodic (uniqueDiff_right i.h.geometry hx1)
    (S := fun t => Icc (P.x0 t) 1)
    (fun t => ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩)
    (fun t => uniqueDiffOn_Icc (i.h.geometry.interface_inside t).2 (P.x0 t)
      ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩)
    (fun _ _ hz => hz) hdp (i.hAp.of_le h12) i.pAp
  obtain ⟨κ, hκ, dec⟩ := physical_profile_decay i.h i.hx i.sAm i.sfm i.hum i.sAp i.sfp i.hup
    i.ip.1 i.ip.2 i.tr i.ph
  have hspan : 0 ≤ P.stateHi - P.stateLo := by linarith
  refine ⟨max (Cl * (P.stateHi - P.stateLo)) (Cr * (P.stateHi - P.stateLo)) + 1,
    by positivity, κ, hκ, fun t ξ => ⟨?_, ?_⟩⟩
  · intro hξ
    have hampl : ∀ s, φm (P.x0 s) s + Qm ξ s ∈ Icc P.stateLo P.stateHi := by
      intro s
      have hlo : P.stateLo ≤ φm (P.x0 s) s :=
        (i.h.range_m (P.x0 s, s) ⟨(i.h.geometry.interface_inside s).1.le, le_rfl⟩).1
      have hhi : φp (P.x0 s) s ≤ P.stateHi :=
        (i.h.range_p (P.x0 s, s) ⟨le_rfl, (i.h.geometry.interface_inside s).2.le⟩).2
      obtain ⟨lo, up⟩ := (q.L s).amplitude ξ hξ
      exact ⟨by linarith only [hlo, lo], by linarith only [up, (i.tr.in_interval s).2, hhi]⟩
    have hphi : φm (P.x0 t) t ∈ Icc P.stateLo P.stateHi :=
      i.h.range_m (P.x0 t, t) ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩
    have hQ : |Qm ξ t| ≤ (P.stateHi - P.stateLo) * Real.exp (-κ * |ξ|) := by
      have h := (dec t (fun y => Qm y t) (fun y => Qp y t) (q.L t) (q.R t)).1 ξ hξ
      rw [abs_of_nonpos hξ]
      convert h using 1
      ring_nf
    have hdiff : |φm (P.x0 t) t + Qm ξ t - φm (P.x0 t) t| = |Qm ξ t| := by
      congr 1; ring
    have := (bl t _ (hampl t)).2.2.2 _ hphi
    rw [hdiff] at this
    calc |_| ≤ Cl * |Qm ξ t| := this
      _ ≤ Cl * ((P.stateHi - P.stateLo) * Real.exp (-κ * |ξ|)) :=
          mul_le_mul_of_nonneg_left hQ hCl
      _ ≤ _ := by
          have h1 : Cl * (P.stateHi - P.stateLo) ≤
              max (Cl * (P.stateHi - P.stateLo)) (Cr * (P.stateHi - P.stateLo)) :=
            le_max_left _ _
          nlinarith only [h1, Real.exp_pos (-κ * |ξ|)]
  · intro hξ
    have hampl : ∀ s, φp (P.x0 s) s + Qp ξ s ∈ Icc P.stateLo P.stateHi := by
      intro s
      have hlo : P.stateLo ≤ φm (P.x0 s) s :=
        (i.h.range_m (P.x0 s, s) ⟨(i.h.geometry.interface_inside s).1.le, le_rfl⟩).1
      have hhi : φp (P.x0 s) s ≤ P.stateHi :=
        (i.h.range_p (P.x0 s, s) ⟨le_rfl, (i.h.geometry.interface_inside s).2.le⟩).2
      obtain ⟨lo, up⟩ := (q.R s).amplitude ξ hξ
      exact ⟨by linarith only [lo, (i.tr.in_interval s).1, hlo], by linarith only [up, hhi]⟩
    have hphi : φp (P.x0 t) t ∈ Icc P.stateLo P.stateHi :=
      i.h.range_p (P.x0 t, t) ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩
    have hQ : |Qp ξ t| ≤ (P.stateHi - P.stateLo) * Real.exp (-κ * |ξ|) := by
      have h := (dec t (fun y => Qm y t) (fun y => Qp y t) (q.L t) (q.R t)).2 ξ hξ
      rwa [abs_of_nonneg hξ]
    have hdiff : |φp (P.x0 t) t + Qp ξ t - φp (P.x0 t) t| = |Qp ξ t| := by
      congr 1; ring
    have := (br t _ (hampl t)).2.2.2 _ hphi
    rw [hdiff] at this
    calc |_| ≤ Cr * |Qp ξ t| := this
      _ ≤ Cr * ((P.stateHi - P.stateLo) * Real.exp (-κ * |ξ|)) :=
          mul_le_mul_of_nonneg_left hQ hCr
      _ ≤ _ := by
          have h1 : Cr * (P.stateHi - P.stateLo) ≤
              max (Cl * (P.stateHi - P.stateLo)) (Cr * (P.stateHi - P.stateLo)) :=
            le_max_right _ _
          nlinarith only [h1, Real.exp_pos (-κ * |ξ|)]
theorem deltaF_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C > 0, ∃ κ > 0, ∀ t ξ,
      (ξ ≤ 0 →
        |P.fm (φm (P.x0 t) t + Qm ξ t) (P.x0 t) t 0
            - P.fm (φm (P.x0 t) t) (P.x0 t) t 0| ≤ C * Real.exp (-κ * |ξ|)) ∧
      (0 ≤ ξ →
        |P.fp (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t 0
            - P.fp (φp (P.x0 t) t) (P.x0 t) t 0| ≤ C * Real.exp (-κ * |ξ|)) := by
  have hl := state_interval_nondegenerate i.h
  have h13 : (1 : ℕ∞ω) ≤ 3 := by norm_num
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have hx1 : ContDiff ℝ 1 P.x0 := i.hx.of_le h13
  have hdm : ∀ p : ℝ × ℝ, (p.1, p.2 + P.T) ∈ leftClosed P.x0 ↔ p ∈ leftClosed P.x0 := by
    intro p
    have hp := i.h.geometry.interface_periodic p.2
    simp only [leftClosed, mem_ofPred_eq, hp]
  have hdp : ∀ p : ℝ × ℝ, (p.1, p.2 + P.T) ∈ rightClosed P.x0 ↔ p ∈ rightClosed P.x0 := by
    intro p
    have hp := i.h.geometry.interface_periodic p.2
    simp only [rightClosed, mem_ofPred_eq, hp]
  obtain ⟨Cl, hCl, bl⟩ := slice_bounds (A := P.fm) hl i.hE i.h.geometry.period_pos
    i.hx.continuous i.h.geometry.interface_periodic (uniqueDiff_left i.h.geometry hx1)
    (S := fun t => Icc (-1) (P.x0 t))
    (fun t => ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩)
    (fun t => uniqueDiffOn_Icc (i.h.geometry.interface_inside t).1 (P.x0 t)
      ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩)
    (fun _ _ hz => hz) hdm (i.hfm.of_le h12) i.pfm
  obtain ⟨Cr, hCr, br⟩ := slice_bounds (A := P.fp) hl i.hE i.h.geometry.period_pos
    i.hx.continuous i.h.geometry.interface_periodic (uniqueDiff_right i.h.geometry hx1)
    (S := fun t => Icc (P.x0 t) 1)
    (fun t => ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩)
    (fun t => uniqueDiffOn_Icc (i.h.geometry.interface_inside t).2 (P.x0 t)
      ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩)
    (fun _ _ hz => hz) hdp (i.hfp.of_le h12) i.pfp
  obtain ⟨κ, hκ, dec⟩ := physical_profile_decay i.h i.hx i.sAm i.sfm i.hum i.sAp i.sfp i.hup
    i.ip.1 i.ip.2 i.tr i.ph
  have hspan : 0 ≤ P.stateHi - P.stateLo := by linarith
  refine ⟨max (Cl * (P.stateHi - P.stateLo)) (Cr * (P.stateHi - P.stateLo)) + 1,
    by positivity, κ, hκ, fun t ξ => ⟨?_, ?_⟩⟩
  · intro hξ
    have hampl : ∀ s, φm (P.x0 s) s + Qm ξ s ∈ Icc P.stateLo P.stateHi := by
      intro s
      have hlo : P.stateLo ≤ φm (P.x0 s) s :=
        (i.h.range_m (P.x0 s, s) ⟨(i.h.geometry.interface_inside s).1.le, le_rfl⟩).1
      have hhi : φp (P.x0 s) s ≤ P.stateHi :=
        (i.h.range_p (P.x0 s, s) ⟨le_rfl, (i.h.geometry.interface_inside s).2.le⟩).2
      obtain ⟨lo, up⟩ := (q.L s).amplitude ξ hξ
      exact ⟨by linarith only [hlo, lo], by linarith only [up, (i.tr.in_interval s).2, hhi]⟩
    have hphi : φm (P.x0 t) t ∈ Icc P.stateLo P.stateHi :=
      i.h.range_m (P.x0 t, t) ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩
    have hQ : |Qm ξ t| ≤ (P.stateHi - P.stateLo) * Real.exp (-κ * |ξ|) := by
      have h := (dec t (fun y => Qm y t) (fun y => Qp y t) (q.L t) (q.R t)).1 ξ hξ
      rw [abs_of_nonpos hξ]
      convert h using 1
      ring_nf
    have hdiff : |φm (P.x0 t) t + Qm ξ t - φm (P.x0 t) t| = |Qm ξ t| := by
      congr 1; ring
    have := (bl t _ (hampl t)).2.2.2 _ hphi
    rw [hdiff] at this
    calc |_| ≤ Cl * |Qm ξ t| := this
      _ ≤ Cl * ((P.stateHi - P.stateLo) * Real.exp (-κ * |ξ|)) :=
          mul_le_mul_of_nonneg_left hQ hCl
      _ ≤ _ := by
          have h1 : Cl * (P.stateHi - P.stateLo) ≤
              max (Cl * (P.stateHi - P.stateLo)) (Cr * (P.stateHi - P.stateLo)) :=
            le_max_left _ _
          nlinarith only [h1, Real.exp_pos (-κ * |ξ|)]
  · intro hξ
    have hampl : ∀ s, φp (P.x0 s) s + Qp ξ s ∈ Icc P.stateLo P.stateHi := by
      intro s
      have hlo : P.stateLo ≤ φm (P.x0 s) s :=
        (i.h.range_m (P.x0 s, s) ⟨(i.h.geometry.interface_inside s).1.le, le_rfl⟩).1
      have hhi : φp (P.x0 s) s ≤ P.stateHi :=
        (i.h.range_p (P.x0 s, s) ⟨le_rfl, (i.h.geometry.interface_inside s).2.le⟩).2
      obtain ⟨lo, up⟩ := (q.R s).amplitude ξ hξ
      exact ⟨by linarith only [lo, (i.tr.in_interval s).1, hlo], by linarith only [up, hhi]⟩
    have hphi : φp (P.x0 t) t ∈ Icc P.stateLo P.stateHi :=
      i.h.range_p (P.x0 t, t) ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩
    have hQ : |Qp ξ t| ≤ (P.stateHi - P.stateLo) * Real.exp (-κ * |ξ|) := by
      have h := (dec t (fun y => Qm y t) (fun y => Qp y t) (q.L t) (q.R t)).2 ξ hξ
      rwa [abs_of_nonneg hξ]
    have hdiff : |φp (P.x0 t) t + Qp ξ t - φp (P.x0 t) t| = |Qp ξ t| := by
      congr 1; ring
    have := (br t _ (hampl t)).2.2.2 _ hphi
    rw [hdiff] at this
    calc |_| ≤ Cr * |Qp ξ t| := this
      _ ≤ Cr * ((P.stateHi - P.stateLo) * Real.exp (-κ * |ξ|)) :=
          mul_le_mul_of_nonneg_left hQ hCr
      _ ≤ _ := by
          have h1 : Cr * (P.stateHi - P.stateLo) ≤
              max (Cl * (P.stateHi - P.stateLo)) (Cr * (P.stateHi - P.stateLo)) :=
            le_max_right _ _
          nlinarith only [h1, Real.exp_pos (-κ * |ξ|)]
theorem direction_state_lip (i : Inputs P φm φp p₀ E) {B : ℝ → ℝ → ℝ → ℝ → ℝ}
    {D : Set (ℝ × ℝ)} (hB : ContDiffOn ℝ 2 (full B) (box P.stateLo P.stateHi E D))
    (huD : UniqueDiffOn ℝ D) (hi : ∀ t, (P.x0 t, t) ∈ D)
    (hd : ∀ p : ℝ × ℝ, (p.1, p.2 + P.T) ∈ D ↔ p ∈ D)
    (pB : PeriodicData B P.stateLo P.stateHi E P.T D) (v : BoxPoint) :
    ∃ L ≥ 0, ∀ y ∈ Icc P.stateLo P.stateHi, ∀ e ∈ Icc P.stateLo P.stateHi, ∀ t,
      |direction (box P.stateLo P.stateHi E D) (full B) v (((y, P.x0 t, t), (0 : ℝ)))
        - direction (box P.stateLo P.stateHi E D) (full B) v (((e, P.x0 t, t), (0 : ℝ)))|
        ≤ L * |y - e| := by
  let K := box P.stateLo P.stateHi E D
  have huK : UniqueDiffOn ℝ K :=
    ((uniqueDiffOn_Icc (state_interval_nondegenerate i.h)).prod huD).prod (uniqueDiffOn_Icc i.hE)
  have hdir : ContDiffOn ℝ 1 (direction K (full B) v) K := direction_smooth (n := 1) huK hB v
  have hx1 : ContDiff ℝ 1 P.x0 := i.hx.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)
  have hsamp : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => (((p.1, P.x0 p.2, p.2), (0 : ℝ))))
      (Icc P.stateLo P.stateHi ×ˢ univ) := by
    fun_prop
  have hmap : MapsTo (fun p : ℝ × ℝ => (((p.1, P.x0 p.2, p.2), (0 : ℝ))))
      (Icc P.stateLo P.stateHi ×ˢ univ) K := by
    intro p hp
    exact ⟨⟨hp.1, hi p.2⟩, le_rfl, i.hE.le⟩
  have hg : ContDiffOn ℝ 1
      (Function.uncurry (fun y t => direction K (full B) v (((y, P.x0 t, t), (0 : ℝ)))))
      (Icc P.stateLo P.stateHi ×ˢ univ) := by
    exact hdir.comp hsamp hmap
  have hp : ∀ y ∈ Icc P.stateLo P.stateHi,
      Function.Periodic (fun t => direction K (full B) v (((y, P.x0 t, t), (0 : ℝ)))) P.T := by
    intro y hy t
    let a : BoxPoint := (((0 : ℝ), (0 : ℝ), P.T), (0 : ℝ))
    have eb (q : BoxPoint) : q + a = ((q.1.1, q.1.2.1, q.1.2.2 + P.T), q.2) := by ext <;> simp [a]
    have da (p : ℝ × ℝ) : (p.1, p.2 + P.T) ∈ D ↔ p ∈ D := hd p
    have db (q : BoxPoint) : q + a ∈ K ↔ q ∈ K := by
      rw [eb]; exact and_congr (and_congr_right (fun _ => da q.1.2)) Iff.rfl
    have pbq : ∀ q ∈ K, full B (q + a) = full B q := by
      intro q hq
      show B (q + a).1.1 (q + a).1.2.1 (q + a).1.2.2 (q + a).2
        = B q.1.1 q.1.2.1 q.1.2.2 q.2
      rw [eb]
      exact pB q hq
    have e : ((y, P.x0 t, t), (0 : ℝ)) + a = ((y, P.x0 (t + P.T), t + P.T), (0 : ℝ)) := by
      rw [eb]; simp only [i.h.geometry.interface_periodic]
    change direction K (full B) v (((y, P.x0 (t + P.T), t + P.T), (0 : ℝ)))
      = direction K (full B) v (((y, P.x0 t, t), (0 : ℝ)))
    rw [← e]
    exact direction_shift db pbq v _ ⟨⟨hy, hi t⟩, le_rfl, i.hE.le⟩
  obtain ⟨L, hL, hb⟩ := uniform_state_lip i.h.geometry.period_pos hg hp
  exact ⟨L, hL, fun y hy e he t => hb t y e hy he⟩
theorem abs_add_four (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  have h1 : |a + b + c + d| ≤ |a + b + c| + |d| := abs_add_le _ _
  have h2 : |a + b + c| ≤ |a + b| + |c| := abs_add_le _ _
  have h3 : |a + b| ≤ |a| + |b| := abs_add_le _ _
  linarith only [h1, h2, h3, abs_nonneg a, abs_nonneg b, abs_nonneg c, abs_nonneg d]
theorem delta_deriv_lip_on (i : Inputs P φm φp p₀ E) (J : Set ℝ)
    {B : ℝ → ℝ → ℝ → ℝ → ℝ} {φ Q : ℝ → ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hB : ContDiffOn ℝ 2 (full B) (box P.stateLo P.stateHi E D))
    (huD : UniqueDiffOn ℝ D) (hi : ∀ t, (P.x0 t, t) ∈ D)
    (hdD : ∀ p : ℝ × ℝ, (p.1, p.2 + P.T) ∈ D ↔ p ∈ D)
    (pB : PeriodicData B P.stateLo P.stateHi E P.T D)
    (he : ContDiff ℝ 3 (fun t => φ (P.x0 t) t))
    (htrace : Function.Periodic (fun t => φ (P.x0 t) t) P.T)
    (hptu : ∀ ξ ∈ J, ∀ s, (((φ (P.x0 s) s + Q ξ s), P.x0 s, s), (0 : ℝ)) ∈ box P.stateLo P.stateHi E D)
    (hpte : ∀ s, (((φ (P.x0 s) s), P.x0 s, s), (0 : ℝ)) ∈ box P.stateLo P.stateHi E D) :
    ∃ K₀ ≥ 0, ∃ K₁ ≥ 0, ∀ ξ ∈ J, ∀ t,
      abs (direction (box P.stateLo P.stateHi E D) (full B)
            (((deriv (fun s => φ (P.x0 s) s) t + deriv (Q ξ) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))
            (((φ (P.x0 t) t + Q ξ t), P.x0 t, t), (0 : ℝ))
          - direction (box P.stateLo P.stateHi E D) (full B)
            (((deriv (fun s => φ (P.x0 s) s) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))
            (((φ (P.x0 t) t), P.x0 t, t), (0 : ℝ)))
        ≤ K₀ * |deriv (Q ξ) t| + K₁ * |Q ξ t| := by
  let K := box P.stateLo P.stateHi E D
  have hK1 : ContDiffOn ℝ 1 (full B) K := hB.of_le (by norm_num)
  obtain ⟨U, hU, bU⟩ := direction_bound (A := B) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ))
    (state_interval_nondegenerate i.h) i.hE i.h.geometry.period_pos i.hx.continuous
    i.h.geometry.interface_periodic huD hi hdD hK1 pB
  obtain ⟨L1, hL1, bL1⟩ := direction_state_lip (B := B) (D := D) i hB huD hi hdD pB
    (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ))
  obtain ⟨L2, hL2, bL2⟩ := direction_state_lip (B := B) (D := D) i hB huD hi hdD pB
    (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ))
  obtain ⟨L3, hL3, bL3⟩ := direction_state_lip (B := B) (D := D) i hB huD hi hdD pB
    (((0 : ℝ), (0 : ℝ), (1 : ℝ)), (0 : ℝ))
  obtain ⟨Ce, hCe, be⟩ := bounded_phase i.h.geometry.period_pos
    (he.continuous_deriv (by norm_num)) (period_deriv htrace)
  obtain ⟨Cx, hCx, bx⟩ := bounded_phase i.h.geometry.period_pos
    (i.hx.continuous_deriv (by norm_num)) (period_deriv i.h.geometry.interface_periodic)
  refine ⟨U, hU, Ce * L1 + Cx * L2 + L3, by positivity, fun ξ hξ t => ?_⟩

  set et : ℝ := deriv (fun s => φ (P.x0 s) s) t
  set xt : ℝ := deriv P.x0 t
  set qt : ℝ := deriv (Q ξ) t
  set e : ℝ := φ (P.x0 t) t
  set u : ℝ := e + Q ξ t with hu_def
  have hptu_t : (((u, P.x0 t, t), (0 : ℝ))) ∈ K := by
    have := hptu ξ hξ t
    simpa only [K] using this
  have hpte_t : (((e, P.x0 t, t), (0 : ℝ))) ∈ K := by
    have := hpte t
    simpa only [K] using this

  have hlin (y : ℝ) :
      direction K (full B) (((et, xt, (1 : ℝ)), (0 : ℝ))) (((y, P.x0 t, t), (0 : ℝ)))
      = et * direction K (full B) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) (((y, P.x0 t, t), (0 : ℝ)))
        + xt * direction K (full B) (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ)) (((y, P.x0 t, t), (0 : ℝ)))
        + direction K (full B) (((0 : ℝ), (0 : ℝ), (1 : ℝ)), (0 : ℝ)) (((y, P.x0 t, t), (0 : ℝ))) := by
    have hv2 : (((et, xt, (1 : ℝ)), (0 : ℝ)) : BoxPoint)
        = et • (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ))
          + xt • (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ))
          + (1 : ℝ) • (((0 : ℝ), (0 : ℝ), (1 : ℝ)), (0 : ℝ)) := by ext <;> simp
    simp only [direction, hv2, map_add, map_smul, smul_eq_mul]
    ring
  have hqt : ((((qt), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) : BoxPoint) = qt • (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) := by
    ext <;> simp
  have hsplit :
      direction K (full B) (((et + qt), xt, (1 : ℝ)), (0 : ℝ)) (((u, P.x0 t, t), (0 : ℝ)))
      = direction K (full B) (((et, xt, (1 : ℝ)), (0 : ℝ))) (((u, P.x0 t, t), (0 : ℝ)))
        + qt * direction K (full B) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) (((u, P.x0 t, t), (0 : ℝ))) := by
    have hv : ((((et + qt), xt, (1 : ℝ)), (0 : ℝ)) : BoxPoint)
        = (((et, xt, (1 : ℝ)), (0 : ℝ)) + (((qt), (0 : ℝ), (0 : ℝ)), (0 : ℝ))) := by ext <;> simp
    simp only [direction, hv, hqt, map_add, map_smul, smul_eq_mul]

  have hL : direction K (full B) (((deriv (fun s => φ (P.x0 s) s) t + deriv (Q ξ) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))
        (((u, P.x0 t, t), (0 : ℝ)))
      = qt * direction K (full B) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) (((u, P.x0 t, t), (0 : ℝ)))
        + et * direction K (full B) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) (((u, P.x0 t, t), (0 : ℝ)))
        + xt * direction K (full B) (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ)) (((u, P.x0 t, t), (0 : ℝ)))
        + direction K (full B) (((0 : ℝ), (0 : ℝ), (1 : ℝ)), (0 : ℝ)) (((u, P.x0 t, t), (0 : ℝ))) := by
    rw [show deriv (fun s => φ (P.x0 s) s) t = et from rfl,
      show deriv P.x0 t = xt from rfl, show deriv (Q ξ) t = qt from rfl, hsplit, hlin u]
    ring
  have hR : direction K (full B) (((deriv (fun s => φ (P.x0 s) s) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))
        (((e, P.x0 t, t), (0 : ℝ)))
      = et * direction K (full B) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) (((e, P.x0 t, t), (0 : ℝ)))
        + xt * direction K (full B) (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ)) (((e, P.x0 t, t), (0 : ℝ)))
        + direction K (full B) (((0 : ℝ), (0 : ℝ), (1 : ℝ)), (0 : ℝ)) (((e, P.x0 t, t), (0 : ℝ))) := by
    rw [show deriv (fun s => φ (P.x0 s) s) t = et from rfl, show deriv P.x0 t = xt from rfl, hlin e]

  have hd : direction K (full B) (((et + qt), xt, (1 : ℝ)), (0 : ℝ)) (((u, P.x0 t, t), (0 : ℝ)))
        - direction K (full B) (((et, xt, (1 : ℝ)), (0 : ℝ))) (((e, P.x0 t, t), (0 : ℝ)))
      = qt * direction K (full B) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) (((u, P.x0 t, t), (0 : ℝ)))
        + (et * direction K (full B) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) (((u, P.x0 t, t), (0 : ℝ)))
            - et * direction K (full B) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) (((e, P.x0 t, t), (0 : ℝ))))
        + (xt * direction K (full B) (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ)) (((u, P.x0 t, t), (0 : ℝ)))
            - xt * direction K (full B) (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ)) (((e, P.x0 t, t), (0 : ℝ))))
        + (direction K (full B) (((0 : ℝ), (0 : ℝ), (1 : ℝ)), (0 : ℝ)) (((u, P.x0 t, t), (0 : ℝ)))
            - direction K (full B) (((0 : ℝ), (0 : ℝ), (1 : ℝ)), (0 : ℝ)) (((e, P.x0 t, t), (0 : ℝ)))) := by
    rw [hL, hR]
    ring

  have hmem_u : u ∈ Icc P.stateLo P.stateHi := by
    have := (hptu ξ hξ t).1.1
    simpa only [u, e] using this
  have hmem_e : e ∈ Icc P.stateLo P.stateHi := by
    have := (hpte t).1.1
    simpa only [e] using this
  have hdiff : |u - e| = |Q ξ t| := by simp only [u]; congr 1; ring
  have g1 : |direction K (full B) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) (((u, P.x0 t, t), (0 : ℝ)))
      - direction K (full B) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) (((e, P.x0 t, t), (0 : ℝ)))| ≤ L1 * |Q ξ t| := by
    have := bL1 u hmem_u e hmem_e t
    rwa [hdiff] at this
  have g2 : |direction K (full B) (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ)) (((u, P.x0 t, t), (0 : ℝ)))
      - direction K (full B) (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ)) (((e, P.x0 t, t), (0 : ℝ)))| ≤ L2 * |Q ξ t| := by
    have := bL2 u hmem_u e hmem_e t
    rwa [hdiff] at this
  have g3 : |direction K (full B) (((0 : ℝ), (0 : ℝ), (1 : ℝ)), (0 : ℝ)) (((u, P.x0 t, t), (0 : ℝ)))
      - direction K (full B) (((0 : ℝ), (0 : ℝ), (1 : ℝ)), (0 : ℝ)) (((e, P.x0 t, t), (0 : ℝ)))| ≤ L3 * |Q ξ t| := by
    have := bL3 u hmem_u e hmem_e t
    rwa [hdiff] at this
  have b1 : |direction K (full B) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) (((u, P.x0 t, t), (0 : ℝ)))| ≤ U :=
    bU _ hmem_u t
  have hA : |qt * direction K (full B) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) (((u, P.x0 t, t), (0 : ℝ)))| ≤ U * |qt| := by
    rw [abs_mul]
    calc |qt| * |direction K (full B) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) (((u, P.x0 t, t), (0 : ℝ)))|
        ≤ |qt| * U := mul_le_mul_of_nonneg_left b1 (abs_nonneg _)
      _ = U * |qt| := by ring
  have hB : |et * direction K (full B) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) (((u, P.x0 t, t), (0 : ℝ)))
      - et * direction K (full B) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) (((e, P.x0 t, t), (0 : ℝ)))| ≤ Ce * L1 * |Q ξ t| := by
    rw [← mul_sub, abs_mul]
    calc |et| * |direction K (full B) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) (((u, P.x0 t, t), (0 : ℝ)))
            - direction K (full B) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) (((e, P.x0 t, t), (0 : ℝ)))|
        ≤ Ce * (L1 * |Q ξ t|) := mul_le_mul (be t) g1 (abs_nonneg _) hCe
      _ = Ce * L1 * |Q ξ t| := by ring
  have hC : |xt * direction K (full B) (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ)) (((u, P.x0 t, t), (0 : ℝ)))
      - xt * direction K (full B) (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ)) (((e, P.x0 t, t), (0 : ℝ)))| ≤ Cx * L2 * |Q ξ t| := by
    rw [← mul_sub, abs_mul]
    calc |xt| * |direction K (full B) (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ)) (((u, P.x0 t, t), (0 : ℝ)))
            - direction K (full B) (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ)) (((e, P.x0 t, t), (0 : ℝ)))|
        ≤ Cx * (L2 * |Q ξ t|) := mul_le_mul (bx t) g2 (abs_nonneg _) hCx
      _ = Cx * L2 * |Q ξ t| := by ring

  calc abs (direction K (full B) (((deriv (fun s => φ (P.x0 s) s) t + deriv (Q ξ) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))
            (((φ (P.x0 t) t + Q ξ t), P.x0 t, t), (0 : ℝ))
          - direction K (full B) (((deriv (fun s => φ (P.x0 s) s) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))
            (((φ (P.x0 t) t), P.x0 t, t), (0 : ℝ)))
      = |qt * direction K (full B) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) (((u, P.x0 t, t), (0 : ℝ)))
          + (et * direction K (full B) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) (((u, P.x0 t, t), (0 : ℝ)))
              - et * direction K (full B) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) (((e, P.x0 t, t), (0 : ℝ))))
          + (xt * direction K (full B) (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ)) (((u, P.x0 t, t), (0 : ℝ)))
              - xt * direction K (full B) (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ)) (((e, P.x0 t, t), (0 : ℝ))))
          + (direction K (full B) (((0 : ℝ), (0 : ℝ), (1 : ℝ)), (0 : ℝ)) (((u, P.x0 t, t), (0 : ℝ)))
              - direction K (full B) (((0 : ℝ), (0 : ℝ), (1 : ℝ)), (0 : ℝ)) (((e, P.x0 t, t), (0 : ℝ))))| := by
        have hL' : direction K (full B) (((deriv (fun s => φ (P.x0 s) s) t + deriv (Q ξ) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))
              (((φ (P.x0 t) t + Q ξ t), P.x0 t, t), (0 : ℝ))
            = direction K (full B) (((et + qt), xt, (1 : ℝ)), (0 : ℝ)) (((u, P.x0 t, t), (0 : ℝ))) := by
          rw [show deriv (fun s => φ (P.x0 s) s) t = et from rfl, show deriv P.x0 t = xt from rfl,
            show deriv (Q ξ) t = qt from rfl, show φ (P.x0 t) t = e from rfl, show e + Q ξ t = u from rfl]
        have hR' : direction K (full B) (((deriv (fun s => φ (P.x0 s) s) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))
              (((φ (P.x0 t) t), P.x0 t, t), (0 : ℝ))
            = direction K (full B) (((et, xt, (1 : ℝ)), (0 : ℝ))) (((e, P.x0 t, t), (0 : ℝ))) := by
          rw [show deriv (fun s => φ (P.x0 s) s) t = et from rfl, show deriv P.x0 t = xt from rfl,
            show φ (P.x0 t) t = e from rfl]
        rw [hL', hR']
        exact congrArg (fun x : ℝ => |x|) hd
    _ ≤ |qt * direction K (full B) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) (((u, P.x0 t, t), (0 : ℝ)))|
        + |et * direction K (full B) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) (((u, P.x0 t, t), (0 : ℝ)))
            - et * direction K (full B) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) (((e, P.x0 t, t), (0 : ℝ)))|
        + |xt * direction K (full B) (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ)) (((u, P.x0 t, t), (0 : ℝ)))
            - xt * direction K (full B) (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ)) (((e, P.x0 t, t), (0 : ℝ)))|
        + |direction K (full B) (((0 : ℝ), (0 : ℝ), (1 : ℝ)), (0 : ℝ)) (((u, P.x0 t, t), (0 : ℝ)))
            - direction K (full B) (((0 : ℝ), (0 : ℝ), (1 : ℝ)), (0 : ℝ)) (((e, P.x0 t, t), (0 : ℝ)))| :=
        abs_add_four _ _ _ _
    _ ≤ U * |qt| + (Ce * L1 + Cx * L2 + L3) * |Q ξ t| :=
        (add_le_add (add_le_add (add_le_add hA hB) hC) g3).trans (le_of_eq (by ring))
    _ = U * |deriv (Q ξ) t| + (Ce * L1 + Cx * L2 + L3) * |Q ξ t| := by simp only [qt]
theorem delta_deriv_lip (i : Inputs P φm φp p₀ E) (ξ : ℝ)
    {B : ℝ → ℝ → ℝ → ℝ → ℝ} {φ Q : ℝ → ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hB : ContDiffOn ℝ 2 (full B) (box P.stateLo P.stateHi E D))
    (huD : UniqueDiffOn ℝ D) (hi : ∀ t, (P.x0 t, t) ∈ D)
    (hdD : ∀ p : ℝ × ℝ, (p.1, p.2 + P.T) ∈ D ↔ p ∈ D)
    (pB : PeriodicData B P.stateLo P.stateHi E P.T D)
    (he : ContDiff ℝ 3 (fun t => φ (P.x0 t) t))
    (htrace : Function.Periodic (fun t => φ (P.x0 t) t) P.T)
    (hptu : ∀ s, (((φ (P.x0 s) s + Q ξ s), P.x0 s, s), (0 : ℝ)) ∈ box P.stateLo P.stateHi E D)
    (hpte : ∀ s, (((φ (P.x0 s) s), P.x0 s, s), (0 : ℝ)) ∈ box P.stateLo P.stateHi E D) :
    ∃ K₀ ≥ 0, ∃ K₁ ≥ 0, ∀ t,
      abs (direction (box P.stateLo P.stateHi E D) (full B)
            (((deriv (fun s => φ (P.x0 s) s) t + deriv (Q ξ) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))
            (((φ (P.x0 t) t + Q ξ t), P.x0 t, t), (0 : ℝ))
          - direction (box P.stateLo P.stateHi E D) (full B)
            (((deriv (fun s => φ (P.x0 s) s) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))
            (((φ (P.x0 t) t), P.x0 t, t), (0 : ℝ)))
        ≤ K₀ * |deriv (Q ξ) t| + K₁ * |Q ξ t| := by
  obtain ⟨K₀, hK₀, K₁, hK₁, hb⟩ := delta_deriv_lip_on (J := {ξ}) (φ := φ) (Q := Q) (D := D)
    (B := B) i hB huD hi hdD pB he htrace (fun y hy s => hy ▸ hptu s) hpte
  exact ⟨K₀, hK₀, K₁, hK₁, fun t => hb ξ (mem_singleton ξ) t⟩
theorem combine_decay {K₀ K₁ Cq span κ lam κQ : ℝ}
    (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁) (hspan : 0 ≤ span) (hCq : 0 ≤ Cq)
    (hκl : κ ≤ lam) (hκκ : κ ≤ κQ) (ξ : ℝ) (f q : ℝ)
    (h1 : |f| ≤ Cq * Real.exp (-lam * |ξ|))
    (h2 : |q| ≤ span * Real.exp (-κQ * |ξ|)) :
    K₀ * |f| + K₁ * |q| ≤ (K₀ * Cq + K₁ * span) * Real.exp (-κ * |ξ|) := by
  have hmono1 : Real.exp (-lam * |ξ|) ≤ Real.exp (-κ * |ξ|) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [abs_nonneg ξ, hκl]
  have hmono2 : Real.exp (-κQ * |ξ|) ≤ Real.exp (-κ * |ξ|) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [abs_nonneg ξ, hκκ]
  have hgrow : 0 ≤ Real.exp (-κ * |ξ|) := (Real.exp_pos _).le
  have i1 : K₀ * |f| ≤ K₀ * Cq * Real.exp (-κ * |ξ|) := by
    calc K₀ * |f| ≤ K₀ * (Cq * Real.exp (-lam * |ξ|)) := by
          exact mul_le_mul_of_nonneg_left h1 hK₀
      _ = K₀ * Cq * Real.exp (-lam * |ξ|) := by ring
      _ ≤ K₀ * Cq * Real.exp (-κ * |ξ|) := by
          exact mul_le_mul_of_nonneg_left hmono1 (by positivity : (0:ℝ) ≤ K₀ * Cq)
  have i2 : K₁ * |q| ≤ K₁ * span * Real.exp (-κ * |ξ|) := by
    calc K₁ * |q| ≤ K₁ * (span * Real.exp (-κQ * |ξ|)) := mul_le_mul_of_nonneg_left h2 hK₁
      _ = K₁ * span * Real.exp (-κQ * |ξ|) := by ring
      _ ≤ K₁ * span * Real.exp (-κ * |ξ|) :=
          mul_le_mul_of_nonneg_left hmono2 (by positivity : (0:ℝ) ≤ K₁ * span)
  calc K₀ * |f| + K₁ * |q| ≤ K₀ * Cq * Real.exp (-κ * |ξ|) + K₁ * span * Real.exp (-κ * |ξ|) :=
        add_le_add i1 i2
    _ = (K₀ * Cq + K₁ * span) * Real.exp (-κ * |ξ|) := by ring
theorem left_trace_periodic (i : Inputs P φm φp p₀ E) :
    Function.Periodic (fun t => φm (P.x0 t) t) P.T := fun t => by
  show φm (P.x0 (t + P.T)) (t + P.T) = φm (P.x0 t) t
  rw [i.h.geometry.interface_periodic t]
  exact i.h.periodic_m (P.x0 t, t) ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩
theorem right_trace_periodic (i : Inputs P φm φp p₀ E) :
    Function.Periodic (fun t => φp (P.x0 t) t) P.T := fun t => by
  show φp (P.x0 (t + P.T)) (t + P.T) = φp (P.x0 t) t
  rw [i.h.geometry.interface_periodic t]
  exact i.h.periodic_p (P.x0 t, t) ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩
theorem delta_deriv_exp (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C > 0, ∃ κ > 0, ∀ t,
      (∀ ξ, ξ ≤ 0 →
        |deriv (fun s => P.Am (φm (P.x0 s) s + Qm ξ s) (P.x0 s) s 0
            - P.Am (φm (P.x0 s) s) (P.x0 s) s 0) t| ≤ C * Real.exp (-κ * |ξ|)
        ∧ |deriv (fun s => P.fm (φm (P.x0 s) s + Qm ξ s) (P.x0 s) s 0
            - P.fm (φm (P.x0 s) s) (P.x0 s) s 0) t| ≤ C * Real.exp (-κ * |ξ|))
      ∧ (∀ ξ, 0 ≤ ξ →
        |deriv (fun s => P.Ap (φp (P.x0 s) s + Qp ξ s) (P.x0 s) s 0
            - P.Ap (φp (P.x0 s) s) (P.x0 s) s 0) t| ≤ C * Real.exp (-κ * |ξ|)
        ∧ |deriv (fun s => P.fp (φp (P.x0 s) s + Qp ξ s) (P.x0 s) s 0
            - P.fp (φp (P.x0 s) s) (P.x0 s) s 0) t| ≤ C * Real.exp (-κ * |ξ|)) := by
  have hl := state_interval_nondegenerate i.h
  have h13 : (1 : ℕ∞ω) ≤ 3 := by norm_num
  have hx1 : ContDiff ℝ 1 P.x0 := i.hx.of_le h13
  have hdm : ∀ p : ℝ × ℝ, (p.1, p.2 + P.T) ∈ leftClosed P.x0 ↔ p ∈ leftClosed P.x0 := by
    intro p
    have hp := i.h.geometry.interface_periodic p.2
    simp only [leftClosed, mem_ofPred_eq, hp]
  have hdp : ∀ p : ℝ × ℝ, (p.1, p.2 + P.T) ∈ rightClosed P.x0 ↔ p ∈ rightClosed P.x0 := by
    intro p
    have hp := i.h.geometry.interface_periodic p.2
    simp only [rightClosed, mem_ofPred_eq, hp]
  have hspan : 0 ≤ P.stateHi - P.stateLo := by linarith

  have huM : ∀ ξ, ξ ≤ 0 → ∀ s, (((φm (P.x0 s) s + Qm ξ s), P.x0 s, s), (0 : ℝ)) ∈
      box P.stateLo P.stateHi E (leftClosed P.x0) := by
    intro ξ hξ s
    have hlo : P.stateLo ≤ φm (P.x0 s) s :=
      (i.h.range_m (P.x0 s, s) ⟨(i.h.geometry.interface_inside s).1.le, le_rfl⟩).1
    have hhi : φp (P.x0 s) s ≤ P.stateHi :=
      (i.h.range_p (P.x0 s, s) ⟨le_rfl, (i.h.geometry.interface_inside s).2.le⟩).2
    obtain ⟨lo, up⟩ := (q.L s).amplitude ξ hξ
    exact ⟨⟨⟨by linarith only [hlo, lo], by linarith only [up, (i.tr.in_interval s).2, hhi]⟩,
      (i.h.geometry.interface_inside s).1.le, le_rfl⟩, le_rfl, i.hE.le⟩
  have huP : ∀ ξ, 0 ≤ ξ → ∀ s, (((φp (P.x0 s) s + Qp ξ s), P.x0 s, s), (0 : ℝ)) ∈
      box P.stateLo P.stateHi E (rightClosed P.x0) := by
    intro ξ hξ s
    have hlo : P.stateLo ≤ φm (P.x0 s) s :=
      (i.h.range_m (P.x0 s, s) ⟨(i.h.geometry.interface_inside s).1.le, le_rfl⟩).1
    have hhi : φp (P.x0 s) s ≤ P.stateHi :=
      (i.h.range_p (P.x0 s, s) ⟨le_rfl, (i.h.geometry.interface_inside s).2.le⟩).2
    obtain ⟨lo, up⟩ := (q.R s).amplitude ξ hξ
    exact ⟨⟨⟨by linarith only [lo, (i.tr.in_interval s).1, hlo], by linarith only [up, hhi]⟩,
      le_rfl, (i.h.geometry.interface_inside s).2.le⟩, le_rfl, i.hE.le⟩
  have heM : ∀ s, (((φm (P.x0 s) s), P.x0 s, s), (0 : ℝ)) ∈ box P.stateLo P.stateHi E (leftClosed P.x0) := by
    intro s
    have hy : φm (P.x0 s) s ∈ Icc P.stateLo P.stateHi :=
      i.h.range_m (P.x0 s, s) ⟨(i.h.geometry.interface_inside s).1.le, le_rfl⟩
    exact ⟨⟨hy, (i.h.geometry.interface_inside s).1.le, le_rfl⟩, le_rfl, i.hE.le⟩
  have heP : ∀ s, (((φp (P.x0 s) s), P.x0 s, s), (0 : ℝ)) ∈ box P.stateLo P.stateHi E (rightClosed P.x0) := by
    intro s
    have hy : φp (P.x0 s) s ∈ Icc P.stateLo P.stateHi :=
      i.h.range_p (P.x0 s, s) ⟨le_rfl, (i.h.geometry.interface_inside s).2.le⟩
    exact ⟨⟨hy, le_rfl, (i.h.geometry.interface_inside s).2.le⟩, le_rfl, i.hE.le⟩

  obtain ⟨K₀a, hK₀a, K₁a, hK₁a, hA⟩ := delta_deriv_lip_on (J := Iic 0) (B := P.Am) (φ := φm) (Q := Qm)
    (D := leftClosed P.x0) i i.hAm (uniqueDiff_left i.h.geometry hx1)
    (fun t => ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩) hdm i.pAm
    (left_trace_c3 i.h i.hx i.sAm i.sfm i.hum)
    (left_trace_periodic (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i) huM heM
  obtain ⟨K₀f, hK₀f, K₁f, hK₁f, hF⟩ := delta_deriv_lip_on (J := Iic 0) (B := P.fm) (φ := φm) (Q := Qm)
    (D := leftClosed P.x0) i i.hfm (uniqueDiff_left i.h.geometry hx1)
    (fun t => ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩) hdm i.pfm
    (left_trace_c3 i.h i.hx i.sAm i.sfm i.hum)
    (left_trace_periodic (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i) huM heM
  obtain ⟨K₀A, hK₀A, K₁A, hK₁A, hAA⟩ := delta_deriv_lip_on (J := Ici 0) (B := P.Ap) (φ := φp) (Q := Qp)
    (D := rightClosed P.x0) i i.hAp (uniqueDiff_right i.h.geometry hx1)
    (fun t => ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩) hdp i.pAp
    (right_trace_c3 i.h i.hx i.sAp i.sfp i.hup)
    (right_trace_periodic (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i) huP heP
  obtain ⟨K₀F, hK₀F, K₁F, hK₁F, hFF⟩ := delta_deriv_lip_on (J := Ici 0) (B := P.fp) (φ := φp) (Q := Qp)
    (D := rightClosed P.x0) i i.hfp (uniqueDiff_right i.h.geometry hx1)
    (fun t => ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩) hdp i.pfp
    (right_trace_c3 i.h i.hx i.sAp i.sfp i.hup)
    (right_trace_periodic (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i) huP heP

  obtain ⟨Cq, hCq, lam, hlam, hdt⟩ :=
    TailComparison.physical_dt_decay i.h i.hx i.sAm i.sfm i.hum i.sAp i.sfp i.hup i.ip.1 i.ip.2
      i.tr q.L q.R q.pm q.pp i.ph
  obtain ⟨κQ, hκQ, hdec⟩ := HalfDecay.physical_profile_decay i.h i.hx i.sAm i.sfm i.hum i.sAp i.sfp i.hup
    i.ip.1 i.ip.2 i.tr i.ph
  let span := P.stateHi - P.stateLo
  let Ca := K₀a * Cq + K₁a * span
  let Cf := K₀f * Cq + K₁f * span
  let CA := K₀A * Cq + K₁A * span
  let CF := K₀F * Cq + K₁F * span
  refine ⟨max (max (max Ca Cf) (max CA CF)) 1 + 1, by positivity, min lam κQ, lt_min hlam hκQ,
    fun t => ⟨?_, ?_⟩⟩
  · intro ξ hξ
    have hdA := (deltaA_left_hasDerivAt (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q ξ t hξ).deriv
    have hdF := (deltaF_left_hasDerivAt (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q ξ t hξ).deriv
    have h1 : |deriv (Qm ξ) t| ≤ Cq * Real.exp (-lam * |ξ|) := (hdt t ξ).1 hξ
    have h2 : |Qm ξ t| ≤ span * Real.exp (-κQ * |ξ|) := by
      have h := (hdec t (fun y => Qm y t) (fun y => Qp y t) (q.L t) (q.R t)).1 ξ hξ
      have habs : |ξ| = -ξ := abs_of_nonpos hξ
      rw [habs, show -κQ * -ξ = κQ * ξ from by ring]
      simpa only [span] using h
    have hKMa := combine_decay hK₀a hK₁a hspan hCq.le (min_le_left lam κQ) (min_le_right lam κQ) ξ
      (deriv (Qm ξ) t) (Qm ξ t) h1 h2
    have hKMf := combine_decay hK₀f hK₁f hspan hCq.le (min_le_left lam κQ) (min_le_right lam κQ) ξ
      (deriv (Qm ξ) t) (Qm ξ t) h1 h2
    rw [hdA, hdF]
    refine ⟨(hA ξ hξ t).trans ?_, (hF ξ hξ t).trans ?_⟩
    · refine hKMa.trans ?_
      have hle : Ca ≤ max (max (max Ca Cf) (max CA CF)) 1 :=
        le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
      nlinarith only [hle, Real.exp_pos (-(min lam κQ) * |ξ|)]
    · refine hKMf.trans ?_
      have hle : Cf ≤ max (max (max Ca Cf) (max CA CF)) 1 :=
        le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
      nlinarith only [hle, Real.exp_pos (-(min lam κQ) * |ξ|)]
  · intro ξ hξ
    have hdA := (deltaA_right_hasDerivAt (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q ξ t hξ).deriv
    have hdF := (deltaF_right_hasDerivAt (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q ξ t hξ).deriv
    have h1 : |deriv (Qp ξ) t| ≤ Cq * Real.exp (-lam * |ξ|) := (hdt t ξ).2 hξ
    have h2 : |Qp ξ t| ≤ span * Real.exp (-κQ * |ξ|) := by
      have h := (hdec t (fun y => Qm y t) (fun y => Qp y t) (q.L t) (q.R t)).2 ξ hξ
      have habs : |ξ| = ξ := abs_of_nonneg hξ
      rw [habs]
      simpa only [span] using h
    have hKMA := combine_decay hK₀A hK₁A hspan hCq.le (min_le_left lam κQ) (min_le_right lam κQ) ξ
      (deriv (Qp ξ) t) (Qp ξ t) h1 h2
    have hKMF := combine_decay hK₀F hK₁F hspan hCq.le (min_le_left lam κQ) (min_le_right lam κQ) ξ
      (deriv (Qp ξ) t) (Qp ξ t) h1 h2
    rw [hdA, hdF]
    refine ⟨(hAA ξ hξ t).trans ?_, (hFF ξ hξ t).trans ?_⟩
    · refine hKMA.trans ?_
      have hle : CA ≤ max (max (max Ca Cf) (max CA CF)) 1 :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
      nlinarith only [hle, Real.exp_pos (-(min lam κQ) * |ξ|)]
    · refine hKMF.trans ?_
      have hle : CF ≤ max (max (max Ca Cf) (max CA CF)) 1 :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
      nlinarith only [hle, Real.exp_pos (-(min lam κQ) * |ξ|)]
end DiplomPhysical.Pullback.ProtoR6
