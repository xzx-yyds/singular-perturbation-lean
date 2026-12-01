import SingularPerturbation.Archive.Matching

open Set Filter
open scoped Topology ContDiff
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.FiniteLayerTime
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.InterfaceJets
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.JointCThree
open DiplomPhysical.Pullback.WeightedSource
open DiplomPhysical.Pullback.LayerTimeCore
open DiplomPhysical.Pullback.LayerForcing
open DiplomPhysical.Pullback.TailComparison
namespace DiplomPhysical.Pullback.ProtoR5
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem layerA_left_hasDerivAt_time (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (ξ t : ℝ) (hξ : ξ ≤ 0) :
    HasDerivAt (fun s => layerA P.Am P.x0 φm Qm ξ s)
      (direction (box P.stateLo P.stateHi E (leftClosed P.x0)) (full P.Am)
        (((deriv (fun s => φm (P.x0 s) s) t + deriv (Qm ξ) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))
        (((φm (P.x0 t) t + Qm ξ t), P.x0 t, t), (0 : ℝ))) t := by
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have h13 : (1 : ℕ∞ω) ≤ 3 := by norm_num

  have hm_lo (s : ℝ) : P.stateLo ≤ φm (P.x0 s) s :=
    (i.h.range_m (P.x0 s, s) ⟨(i.h.geometry.interface_inside s).1.le, le_rfl⟩).1
  have hp_hi (s : ℝ) : φp (P.x0 s) s ≤ P.stateHi :=
    (i.h.range_p (P.x0 s, s) ⟨le_rfl, (i.h.geometry.interface_inside s).2.le⟩).2
  have hm : ∀ s, φm (P.x0 s) s + Qm ξ s ∈ Icc P.stateLo P.stateHi := by
    intro s
    obtain ⟨lo, up⟩ := (q.L s).amplitude ξ hξ
    exact ⟨by linarith only [hm_lo s, lo],
           by linarith only [up, (i.tr.in_interval s).2, hp_hi s]⟩

  let γ : ℝ → BoxPoint := fun s => (((φm (P.x0 s) s + Qm ξ s), P.x0 s, s), (0 : ℝ))
  have hpt : ∀ s, γ s ∈ box P.stateLo P.stateHi E (leftClosed P.x0) := by
    intro s
    exact ⟨⟨hm s, (i.h.geometry.interface_inside s).1.le, le_rfl⟩, le_rfl, i.hE.le⟩

  have ce := left_trace_c3 i.h i.hx i.sAm i.sfm i.hum
  have hasE : HasDerivAt (fun s => φm (P.x0 s) s) (deriv (fun s => φm (P.x0 s) s) t) t :=
    (ce.differentiable (by norm_num : (3 : ℕ∞ω) ≠ 0)).differentiableAt.hasDerivAt
  have seg := physical_segments_c1 i.h i.hx i.sAm i.sfm i.hum i.sAp i.sfp i.hup i.ip.1 i.ip.2 i.tr q.L q.R
  have hq : HasDerivAt (fun s => Qm ξ s) (deriv (Qm ξ) t) t :=
    ((endpoint_time_c1 (seg.1 ξ hξ)).differentiable (by norm_num : (1 : ℕ∞ω) ≠ 0)).differentiableAt.hasDerivAt
  have hx0 : HasDerivAt P.x0 (deriv P.x0 t) t :=
    (i.hx.differentiable (by norm_num : (3 : ℕ∞ω) ≠ 0)).differentiableAt.hasDerivAt

  have hγ : HasDerivAt γ
      ((((deriv (fun s => φm (P.x0 s) s) t + deriv (Qm ξ) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))) t :=
    ((hasE.add hq).prodMk (hx0.prodMk (hasDerivAt_id t))).prodMk (hasDerivAt_const t 0)

  have hf : ContDiffOn ℝ 1 (full P.Am) (box P.stateLo P.stateHi E (leftClosed P.x0)) :=
    i.hAm.of_le h12
  let L := fderivWithin ℝ (full P.Am) (box P.stateLo P.stateHi E (leftClosed P.x0)) (γ t)
  have H : HasFDerivWithinAt (full P.Am) L (box P.stateLo P.stateHi E (leftClosed P.x0)) (γ t) :=
    (hf.differentiableOn one_ne_zero _ (hpt t)).hasFDerivWithinAt
  have c := H.comp_hasDerivAt t hγ (Filter.Eventually.of_forall hpt)
  simpa only [direction, L, Function.comp_def, layerA, full] using c
theorem layerA_right_hasDerivAt_time (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (ξ t : ℝ) (hξ : 0 ≤ ξ) :
    HasDerivAt (fun s => layerA P.Ap P.x0 φp Qp ξ s)
      (direction (box P.stateLo P.stateHi E (rightClosed P.x0)) (full P.Ap)
        (((deriv (fun s => φp (P.x0 s) s) t + deriv (Qp ξ) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))
        (((φp (P.x0 t) t + Qp ξ t), P.x0 t, t), (0 : ℝ))) t := by
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have hm_lo (s : ℝ) : P.stateLo ≤ φm (P.x0 s) s :=
    (i.h.range_m (P.x0 s, s) ⟨(i.h.geometry.interface_inside s).1.le, le_rfl⟩).1
  have hp_hi (s : ℝ) : φp (P.x0 s) s ≤ P.stateHi :=
    (i.h.range_p (P.x0 s, s) ⟨le_rfl, (i.h.geometry.interface_inside s).2.le⟩).2
  have hm : ∀ s, φp (P.x0 s) s + Qp ξ s ∈ Icc P.stateLo P.stateHi := by
    intro s
    obtain ⟨lo, up⟩ := (q.R s).amplitude ξ hξ
    exact ⟨by linarith only [lo, (i.tr.in_interval s).1, hm_lo s],
           by linarith only [up, hp_hi s]⟩
  let γ : ℝ → BoxPoint := fun s => (((φp (P.x0 s) s + Qp ξ s), P.x0 s, s), (0 : ℝ))
  have hpt : ∀ s, γ s ∈ box P.stateLo P.stateHi E (rightClosed P.x0) := by
    intro s
    exact ⟨⟨hm s, le_rfl, (i.h.geometry.interface_inside s).2.le⟩, le_rfl, i.hE.le⟩
  have ce := right_trace_c3 i.h i.hx i.sAp i.sfp i.hup
  have hasE : HasDerivAt (fun s => φp (P.x0 s) s) (deriv (fun s => φp (P.x0 s) s) t) t :=
    (ce.differentiable (by norm_num : (3 : ℕ∞ω) ≠ 0)).differentiableAt.hasDerivAt
  have seg := physical_segments_c1 i.h i.hx i.sAm i.sfm i.hum i.sAp i.sfp i.hup i.ip.1 i.ip.2 i.tr q.L q.R
  have hq : HasDerivAt (fun s => Qp ξ s) (deriv (Qp ξ) t) t :=
    ((endpoint_time_c1 (seg.2 ξ hξ)).differentiable (by norm_num : (1 : ℕ∞ω) ≠ 0)).differentiableAt.hasDerivAt
  have hx0 : HasDerivAt P.x0 (deriv P.x0 t) t :=
    (i.hx.differentiable (by norm_num : (3 : ℕ∞ω) ≠ 0)).differentiableAt.hasDerivAt
  have hγ : HasDerivAt γ
      ((((deriv (fun s => φp (P.x0 s) s) t + deriv (Qp ξ) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))) t :=
    ((hasE.add hq).prodMk (hx0.prodMk (hasDerivAt_id t))).prodMk (hasDerivAt_const t 0)
  have hf : ContDiffOn ℝ 1 (full P.Ap) (box P.stateLo P.stateHi E (rightClosed P.x0)) :=
    i.hAp.of_le h12
  let L := fderivWithin ℝ (full P.Ap) (box P.stateLo P.stateHi E (rightClosed P.x0)) (γ t)
  have H : HasFDerivWithinAt (full P.Ap) L (box P.stateLo P.stateHi E (rightClosed P.x0)) (γ t) :=
    (hf.differentiableOn one_ne_zero _ (hpt t)).hasFDerivWithinAt
  have c := H.comp_hasDerivAt t hγ (Filter.Eventually.of_forall hpt)
  simpa only [direction, L, Function.comp_def, layerA, full] using c
theorem layerA_direction_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ K ≥ 0, ∀ t,
      (∀ ξ, ξ ≤ 0 → |direction (box P.stateLo P.stateHi E (leftClosed P.x0)) (full P.Am)
        (((deriv (fun s => φm (P.x0 s) s) t + deriv (Qm ξ) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))
        (((φm (P.x0 t) t + Qm ξ t), P.x0 t, t), (0 : ℝ))| ≤ K) ∧
      (∀ ξ, 0 ≤ ξ → |direction (box P.stateLo P.stateHi E (rightClosed P.x0)) (full P.Ap)
        (((deriv (fun s => φp (P.x0 s) s) t + deriv (Qp ξ) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))
        (((φp (P.x0 t) t + Qp ξ t), P.x0 t, t), (0 : ℝ))| ≤ K) := by
  have hl := state_interval_nondegenerate i.h
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have h13 : (1 : ℕ∞ω) ≤ 3 := by norm_num
  have hT := i.h.geometry.period_pos
  have hx1 : ContDiff ℝ 1 P.x0 := i.hx.of_le h13

  have him (t : ℝ) : (P.x0 t, t) ∈ leftClosed P.x0 :=
    ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩
  have hip (t : ℝ) : (P.x0 t, t) ∈ rightClosed P.x0 :=
    ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩
  have hdm (p : ℝ × ℝ) : (p.1, p.2 + P.T) ∈ leftClosed P.x0 ↔ p ∈ leftClosed P.x0 := by
    have := i.h.geometry.interface_periodic p.2
    simp only [leftClosed, mem_ofPred_eq, this]
  have hdp (p : ℝ × ℝ) : (p.1, p.2 + P.T) ∈ rightClosed P.x0 ↔ p ∈ rightClosed P.x0 := by
    have := i.h.geometry.interface_periodic p.2
    simp only [rightClosed, mem_ofPred_eq, this]
  have udm : UniqueDiffOn ℝ (leftClosed P.x0) := uniqueDiff_left i.h.geometry hx1
  have udp : UniqueDiffOn ℝ (rightClosed P.x0) := uniqueDiff_right i.h.geometry hx1

  obtain ⟨C1m, hC1m, b1m⟩ := direction_bound (A := P.Am) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ))
    hl i.hE hT i.hx.continuous i.h.geometry.interface_periodic udm him hdm (i.hAm.of_le h12) i.pAm
  obtain ⟨C2m, hC2m, b2m⟩ := direction_bound (A := P.Am) (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ))
    hl i.hE hT i.hx.continuous i.h.geometry.interface_periodic udm him hdm (i.hAm.of_le h12) i.pAm
  obtain ⟨C3m, hC3m, b3m⟩ := direction_bound (A := P.Am) (((0 : ℝ), (0 : ℝ), (1 : ℝ)), (0 : ℝ))
    hl i.hE hT i.hx.continuous i.h.geometry.interface_periodic udm him hdm (i.hAm.of_le h12) i.pAm
  obtain ⟨C1p, hC1p, b1p⟩ := direction_bound (A := P.Ap) (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ))
    hl i.hE hT i.hx.continuous i.h.geometry.interface_periodic udp hip hdp (i.hAp.of_le h12) i.pAp
  obtain ⟨C2p, hC2p, b2p⟩ := direction_bound (A := P.Ap) (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ))
    hl i.hE hT i.hx.continuous i.h.geometry.interface_periodic udp hip hdp (i.hAp.of_le h12) i.pAp
  obtain ⟨C3p, hC3p, b3p⟩ := direction_bound (A := P.Ap) (((0 : ℝ), (0 : ℝ), (1 : ℝ)), (0 : ℝ))
    hl i.hE hT i.hx.continuous i.h.geometry.interface_periodic udp hip hdp (i.hAp.of_le h12) i.pAp

  obtain ⟨Cq, hCq, lam, hlam, hqbd⟩ :=
    TailComparison.physical_dt_decay i.h i.hx i.sAm i.sfm i.hum i.sAp i.sfp i.hup i.ip.1 i.ip.2
      i.tr q.L q.R q.pm q.pp i.ph

  have pe_m : Function.Periodic (fun s => φm (P.x0 s) s) P.T := fun t => by
    show φm (P.x0 (t + P.T)) (t + P.T) = φm (P.x0 t) t
    rw [i.h.geometry.interface_periodic t]
    exact i.h.periodic_m (P.x0 t, t) (him t)
  have pp_m : Function.Periodic (fun s => φp (P.x0 s) s) P.T := fun t => by
    show φp (P.x0 (t + P.T)) (t + P.T) = φp (P.x0 t) t
    rw [i.h.geometry.interface_periodic t]
    exact i.h.periodic_p (P.x0 t, t) (hip t)
  have cem := left_trace_c3 i.h i.hx i.sAm i.sfm i.hum
  have cep := right_trace_c3 i.h i.hx i.sAp i.sfp i.hup
  obtain ⟨Cem, hCem, bedm⟩ := bounded_phase hT (cem.continuous_deriv (by norm_num)) (period_deriv pe_m)
  obtain ⟨Cep, hCep, bedp⟩ := bounded_phase hT (cep.continuous_deriv (by norm_num)) (period_deriv pp_m)
  obtain ⟨Cx, hCx, bxd⟩ := bounded_phase hT (i.hx.continuous_deriv (by norm_num))
    (period_deriv i.h.geometry.interface_periodic)

  let Ce := max Cem Cep
  have hCe : 0 ≤ Ce := hCem.trans (le_max_left _ _)
  let C1 := max C1m C1p
  let C2 := max C2m C2p
  let C3 := max C3m C3p
  have hC1 : 0 ≤ C1 := hC1m.trans (le_max_left _ _)
  have hC2 : 0 ≤ C2 := hC2m.trans (le_max_left _ _)
  have hC3 : 0 ≤ C3 := hC3m.trans (le_max_left _ _)
  refine ⟨(Ce + Cq) * C1 + Cx * C2 + C3, by positivity, ?_⟩
  intro t
  have hexp : ∀ ξ : ℝ, Real.exp (-lam * |ξ|) ≤ 1 := fun ξ =>
    Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg ξ, hlam])
  constructor
  · intro ξ hξ

    have hu : φm (P.x0 t) t + Qm ξ t ∈ Icc P.stateLo P.stateHi := by
      have hlo : P.stateLo ≤ φm (P.x0 t) t :=
        (i.h.range_m (P.x0 t, t) (him t)).1
      have hhi : φp (P.x0 t) t ≤ P.stateHi :=
        (i.h.range_p (P.x0 t, t) (hip t)).2
      obtain ⟨lo, up⟩ := (q.L t).amplitude ξ hξ
      exact ⟨by linarith only [hlo, lo], by linarith only [up, (i.tr.in_interval t).2, hhi]⟩

    have hlin : direction (box P.stateLo P.stateHi E (leftClosed P.x0)) (full P.Am)
        (((deriv (fun s => φm (P.x0 s) s) t + deriv (Qm ξ) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))
        (((φm (P.x0 t) t + Qm ξ t), P.x0 t, t), (0 : ℝ))
        = (deriv (fun s => φm (P.x0 s) s) t + deriv (Qm ξ) t) *
            direction (box P.stateLo P.stateHi E (leftClosed P.x0)) (full P.Am)
              (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) (((φm (P.x0 t) t + Qm ξ t), P.x0 t, t), (0 : ℝ))
          + deriv P.x0 t *
            direction (box P.stateLo P.stateHi E (leftClosed P.x0)) (full P.Am)
              (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ)) (((φm (P.x0 t) t + Qm ξ t), P.x0 t, t), (0 : ℝ))
          + direction (box P.stateLo P.stateHi E (leftClosed P.x0)) (full P.Am)
              (((0 : ℝ), (0 : ℝ), (1 : ℝ)), (0 : ℝ)) (((φm (P.x0 t) t + Qm ξ t), P.x0 t, t), (0 : ℝ)) := by
      simp only [direction]
      rw [show (((deriv (fun s => φm (P.x0 s) s) t + deriv (Qm ξ) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))
          = (deriv (fun s => φm (P.x0 s) s) t + deriv (Qm ξ) t) • (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ))
            + deriv P.x0 t • (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ))
            + (1 : ℝ) • (((0 : ℝ), (0 : ℝ), (1 : ℝ)), (0 : ℝ)) from by
        ext <;> simp]
      rw [map_add, map_add, map_smul, map_smul, map_smul]
      simp only [smul_eq_mul]
      ring
    rw [hlin]
    set X := (deriv (fun s => φm (P.x0 s) s) t + deriv (Qm ξ) t) *
        direction (box P.stateLo P.stateHi E (leftClosed P.x0)) (full P.Am)
          (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) (((φm (P.x0 t) t + Qm ξ t), P.x0 t, t), (0 : ℝ)) with hX
    set Y := deriv P.x0 t *
        direction (box P.stateLo P.stateHi E (leftClosed P.x0)) (full P.Am)
          (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ)) (((φm (P.x0 t) t + Qm ξ t), P.x0 t, t), (0 : ℝ)) with hY
    set Z := direction (box P.stateLo P.stateHi E (leftClosed P.x0)) (full P.Am)
        (((0 : ℝ), (0 : ℝ), (1 : ℝ)), (0 : ℝ)) (((φm (P.x0 t) t + Qm ξ t), P.x0 t, t), (0 : ℝ)) with hZ
    have d1 := b1m _ hu t
    have d2 := b2m _ hu t
    have d3 := b3m _ hu t
    have e1 : |deriv (fun s => φm (P.x0 s) s) t| ≤ Ce := (bedm t).trans (le_max_left _ _)
    have q1 := (hqbd t ξ).1 hξ
    have q2 : |deriv (Qm ξ) t| ≤ Cq := q1.trans (mul_le_of_le_one_right hCq.le (hexp ξ))
    have k1 : |deriv (fun s => φm (P.x0 s) s) t + deriv (Qm ξ) t| ≤ Ce + Cq :=
      (abs_add_le _ _).trans (add_le_add e1 q2)
    have m1 : |X| ≤ (Ce + Cq) * C1 := by
      rw [hX, abs_mul]
      exact mul_le_mul k1 (d1.trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
    have m2 : |Y| ≤ Cx * C2 := by
      rw [hY, abs_mul]
      exact mul_le_mul (bxd t) (d2.trans (le_max_left _ _)) (abs_nonneg _) hCx
    have m3 : |Z| ≤ C3 := hZ ▸ d3.trans (le_max_left _ _)
    have h1 : |X + Y + Z| ≤ |X| + |Y| + |Z| := by
      have h2 : |X + Y| ≤ |X| + |Y| := abs_add_le X Y
      have h3 : |X + Y + Z| ≤ |X + Y| + |Z| := abs_add_le (X + Y) Z
      linarith only [h2, h3]
    linarith only [h1, m1, m2, m3]
  · intro ξ hξ
    have hu : φp (P.x0 t) t + Qp ξ t ∈ Icc P.stateLo P.stateHi := by
      have hlo : P.stateLo ≤ φm (P.x0 t) t :=
        (i.h.range_m (P.x0 t, t) (him t)).1
      have hhi : φp (P.x0 t) t ≤ P.stateHi :=
        (i.h.range_p (P.x0 t, t) (hip t)).2
      obtain ⟨lo, up⟩ := (q.R t).amplitude ξ hξ
      exact ⟨by linarith only [lo, (i.tr.in_interval t).1, hlo], by linarith only [up, hhi]⟩
    have hlin : direction (box P.stateLo P.stateHi E (rightClosed P.x0)) (full P.Ap)
        (((deriv (fun s => φp (P.x0 s) s) t + deriv (Qp ξ) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))
        (((φp (P.x0 t) t + Qp ξ t), P.x0 t, t), (0 : ℝ))
        = (deriv (fun s => φp (P.x0 s) s) t + deriv (Qp ξ) t) *
            direction (box P.stateLo P.stateHi E (rightClosed P.x0)) (full P.Ap)
              (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) (((φp (P.x0 t) t + Qp ξ t), P.x0 t, t), (0 : ℝ))
          + deriv P.x0 t *
            direction (box P.stateLo P.stateHi E (rightClosed P.x0)) (full P.Ap)
              (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ)) (((φp (P.x0 t) t + Qp ξ t), P.x0 t, t), (0 : ℝ))
          + direction (box P.stateLo P.stateHi E (rightClosed P.x0)) (full P.Ap)
              (((0 : ℝ), (0 : ℝ), (1 : ℝ)), (0 : ℝ)) (((φp (P.x0 t) t + Qp ξ t), P.x0 t, t), (0 : ℝ)) := by
      simp only [direction]
      rw [show (((deriv (fun s => φp (P.x0 s) s) t + deriv (Qp ξ) t), deriv P.x0 t, (1 : ℝ)), (0 : ℝ))
          = (deriv (fun s => φp (P.x0 s) s) t + deriv (Qp ξ) t) • (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ))
            + deriv P.x0 t • (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ))
            + (1 : ℝ) • (((0 : ℝ), (0 : ℝ), (1 : ℝ)), (0 : ℝ)) from by
        ext <;> simp]
      rw [map_add, map_add, map_smul, map_smul, map_smul]
      simp only [smul_eq_mul]
      ring
    rw [hlin]
    set X := (deriv (fun s => φp (P.x0 s) s) t + deriv (Qp ξ) t) *
        direction (box P.stateLo P.stateHi E (rightClosed P.x0)) (full P.Ap)
          (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) (((φp (P.x0 t) t + Qp ξ t), P.x0 t, t), (0 : ℝ)) with hX
    set Y := deriv P.x0 t *
        direction (box P.stateLo P.stateHi E (rightClosed P.x0)) (full P.Ap)
          (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ)) (((φp (P.x0 t) t + Qp ξ t), P.x0 t, t), (0 : ℝ)) with hY
    set Z := direction (box P.stateLo P.stateHi E (rightClosed P.x0)) (full P.Ap)
        (((0 : ℝ), (0 : ℝ), (1 : ℝ)), (0 : ℝ)) (((φp (P.x0 t) t + Qp ξ t), P.x0 t, t), (0 : ℝ)) with hZ
    have d1 := b1p _ hu t
    have d2 := b2p _ hu t
    have d3 := b3p _ hu t
    have e1 : |deriv (fun s => φp (P.x0 s) s) t| ≤ Ce := (bedp t).trans (le_max_right _ _)
    have q1 := (hqbd t ξ).2 hξ
    have q2 : |deriv (Qp ξ) t| ≤ Cq := q1.trans (mul_le_of_le_one_right hCq.le (hexp ξ))
    have k1 : |deriv (fun s => φp (P.x0 s) s) t + deriv (Qp ξ) t| ≤ Ce + Cq :=
      (abs_add_le _ _).trans (add_le_add e1 q2)
    have m1 : |X| ≤ (Ce + Cq) * C1 := by
      rw [hX, abs_mul]
      exact mul_le_mul k1 (d1.trans (le_max_right _ _)) (abs_nonneg _) (by positivity)
    have m2 : |Y| ≤ Cx * C2 := by
      rw [hY, abs_mul]
      exact mul_le_mul (bxd t) (d2.trans (le_max_right _ _)) (abs_nonneg _) hCx
    have m3 : |Z| ≤ C3 := hZ ▸ d3.trans (le_max_right _ _)
    have h1 : |X + Y + Z| ≤ |X| + |Y| + |Z| := by
      have h2 : |X + Y| ≤ |X| + |Y| := abs_add_le X Y
      have h3 : |X + Y + Z| ≤ |X + Y| + |Z| := abs_add_le (X + Y) Z
      linarith only [h2, h3]
    linarith only [h1, m1, m2, m3]
end DiplomPhysical.Pullback.ProtoR5
