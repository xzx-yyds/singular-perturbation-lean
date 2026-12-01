import SingularPerturbation.Rev129D3Monotone

set_option autoImplicit false

namespace Rev129PeriodicTransmission

open MeasureTheory Set Filter DiplomPhysical DiplomPhysical.Pullback.FirstJet
  DiplomPhysical.Pullback.RegularData Rev126ReviewPlanD4
open scoped Topology Interval ContDiff Classical

noncomputable def d3Lim {P : EquationData} {E ε : ℝ} {α β : Field}
    (hs : SideSmoothInputs P E ε) (hb : OrderedBarrierPair P ε α β)
    (c : D3Constants P E ε α β) : Field :=
  fun x t => ⨆ n : ℕ, d3Seq hs hb c n x t

private lemma d3Seq_bddAbove {P : EquationData} {E ε : ℝ} {α β : Field}
    (hs : SideSmoothInputs P E ε) (hb : OrderedBarrierPair P ε α β)
    (c : D3Constants P E ε α β) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    BddAbove (Set.range fun n : ℕ => d3Seq hs hb c n p.1 p.2) :=
  ⟨β p.1 p.2, by rintro _ ⟨n, rfl⟩; exact (d3Seq_trapped hs hb c n p hp).2⟩

private lemma d3Seq_monotone_nat {P : EquationData} {E ε : ℝ} {α β : Field}
    (hs : SideSmoothInputs P E ε) (hb : OrderedBarrierPair P ε α β)
    (c : D3Constants P E ε α β) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    Monotone (fun n : ℕ => d3Seq hs hb c n p.1 p.2) :=
  monotone_nat_of_le_succ fun n => d3Seq_monotone hs hb c n p hp

lemma d3Lim_tendsto {P : EquationData} {E ε : ℝ} {α β : Field}
    (hs : SideSmoothInputs P E ε) (hb : OrderedBarrierPair P ε α β)
    (c : D3Constants P E ε α β) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    Tendsto (fun n : ℕ => d3Seq hs hb c n p.1 p.2) atTop (𝓝 (d3Lim hs hb c p.1 p.2)) :=
  tendsto_atTop_ciSup (d3Seq_monotone_nat hs hb c hp) (d3Seq_bddAbove hs hb c hp)

lemma d3Lim_trapped {P : EquationData} {E ε : ℝ} {α β : Field}
    (hs : SideSmoothInputs P E ε) (hb : OrderedBarrierPair P ε α β)
    (c : D3Constants P E ε α β) :
    Trapped α (d3Lim hs hb c) β := by
  intro p hp
  have hbdd := d3Seq_bddAbove hs hb c hp
  refine ⟨?_, ?_⟩
  · have h0 : α p.1 p.2 = d3Seq hs hb c 0 p.1 p.2 := rfl
    rw [h0]
    exact le_ciSup hbdd 0
  · exact ciSup_le fun n => (d3Seq_trapped hs hb c n p hp).2

lemma d3Lim_periodic {P : EquationData} {E ε : ℝ} {α β : Field}
    (hs : SideSmoothInputs P E ε) (hb : OrderedBarrierPair P ε α β)
    (c : D3Constants P E ε α β) :
    ∀ x ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ, d3Lim hs hb c x (t + P.T) = d3Lim hs hb c x t := by
  intro x hx t
  dsimp [d3Lim]
  congr 1; funext n
  exact (d3Seq_admissible hs hb c n).periodic x hx t

lemma d3Lim_parabolicHolder {P : EquationData} {E ε : ℝ} {α β : Field}
    (hs : SideSmoothInputs P E ε) (hb : OrderedBarrierPair P ε α β)
    (c : D3Constants P E ε α β) :
    ∀ p ∈ closedStrip, ∀ q ∈ closedStrip,
      |d3Lim hs hb c p.1 p.2 - d3Lim hs hb c q.1 q.2| ≤
        mildMapHolderConst c * (parabolicDist p q) ^ (1 / 2 : ℝ) := by
  intro p hp q hq
  have hp_t := (d3Lim_tendsto hs hb c hp).comp (tendsto_add_atTop_nat 1)
  have hq_t := (d3Lim_tendsto hs hb c hq).comp (tendsto_add_atTop_nat 1)
  have h_abs : Tendsto (fun n : ℕ => |d3Seq hs hb c (n + 1) p.1 p.2 - d3Seq hs hb c (n + 1) q.1 q.2|)
      atTop (𝓝 |d3Lim hs hb c p.1 p.2 - d3Lim hs hb c q.1 q.2|) :=
    (hp_t.sub hq_t).abs
  refine le_of_tendsto h_abs (Eventually.of_forall fun n => ?_)
  exact d3Seq_uniform_parabolicHolder hs hb c n p hp q hq

private lemma parabolicHolder_continuousOn {f : Field} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ p ∈ closedStrip, ∀ q ∈ closedStrip,
      |f p.1 p.2 - f q.1 q.2| ≤ L * (parabolicDist p q) ^ (1 / 2 : ℝ)) :
    ContinuousOn (Function.uncurry f) closedStrip := by
  rw [Metric.continuousOn_iff]
  intro p hp ε₀ hε₀
  let Lp := L + 1
  have hLp : 0 < Lp := by linarith
  let s : ℝ := ε₀ / (2 * Lp)
  have hs_pos : 0 < s := by positivity
  let ρ : ℝ := min (s ^ 2 / 2) ((s ^ 2 / 2) ^ 2)
  refine ⟨ρ, by positivity, fun q hq hdist => ?_⟩
  rw [Prod.dist_eq] at hdist
  have h1 : |q.1 - p.1| < s ^ 2 / 2 := by
    have := (max_lt_iff.mp (hdist.trans_le (min_le_left _ _))).1
    simpa [Real.dist_eq] using this
  have h2 : |q.2 - p.2| < (s ^ 2 / 2) ^ 2 := by
    have := (max_lt_iff.mp (hdist.trans_le (min_le_right _ _))).2
    simpa [Real.dist_eq] using this
  have hsq : Real.sqrt |q.2 - p.2| < s ^ 2 / 2 := by
    have := Real.sqrt_lt_sqrt (abs_nonneg _) h2
    rwa [Real.sqrt_sq (by positivity)] at this
  have hpd_lt : parabolicDist q p < s ^ 2 := by
    dsimp [parabolicDist]; linarith
  have hpd_nn : 0 ≤ parabolicDist q p := add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hrpow : (parabolicDist q p) ^ (1 / 2 : ℝ) ≤ s := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_sqrt hpd_lt.le).trans_eq (Real.sqrt_sq hs_pos.le)
  have hbd := hf q hq p hp
  rw [Real.dist_eq]
  calc |f q.1 q.2 - f p.1 p.2| ≤ L * (parabolicDist q p) ^ (1 / 2 : ℝ) := hbd
    _ ≤ Lp * s := mul_le_mul (by linarith) hrpow (Real.rpow_nonneg hpd_nn _) hLp.le
    _ = ε₀ / 2 := by dsimp [Lp, s]; field_simp [hLp.ne']
    _ < ε₀ := by linarith

lemma d3Lim_admissible {P : EquationData} {E ε : ℝ} {α β : Field}
    (hs : SideSmoothInputs P E ε) (hb : OrderedBarrierPair P ε α β)
    (c : D3Constants P E ε α β) :
    D3Admissible P (d3Lim hs hb c) where
  continuous := parabolicHolder_continuousOn (by
      dsimp [mildMapHolderConst]
      have := c.Mdx_nn; have := c.Mdt_nn; have := c.Md_nn
      have := c.Umax_nn; have := c.bounds.N_nn; have := c.bounds.M_nn; have := c.K_lam_nn
      positivity [c.lam_pos.le])
    (d3Lim_parabolicHolder hs hb c)
  periodic := d3Lim_periodic hs hb c
  range := fun p hp =>
    ⟨(hb.range_lower p hp).1.trans (d3Lim_trapped hs hb c p hp).1,
     (d3Lim_trapped hs hb c p hp).2.trans (hb.range_upper p hp).2⟩

lemma d3Lim_localHolder {P : EquationData} {E ε : ℝ} {α β : Field}
    (hs : SideSmoothInputs P E ε) (hb : OrderedBarrierPair P ε α β)
    (c : D3Constants P E ε α β) :
    D3LocalHolder P (d3Lim hs hb c) :=
  d3_localHolder_of_global
    ⟨mildMapHolderConst c, by
      dsimp [mildMapHolderConst]
      have := c.Mdx_nn; have := c.Mdt_nn; have := c.Md_nn
      have := c.Umax_nn; have := c.bounds.N_nn; have := c.bounds.M_nn; have := c.K_lam_nn
      positivity [c.lam_pos.le],
      d3Lim_parabolicHolder hs hb c⟩ hs.geometry

private lemma d3_periodic_zmul {P : EquationData} {f : Field}
    (hf : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ, f x (t + P.T) = f x t)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (t : ℝ) (k : ℤ) :
    f x (t + (k : ℝ) * P.T) = f x t := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have heq : t + ((↑(n : ℤ) + 1 : ℤ) : ℝ) * P.T = (t + ((n : ℤ) : ℝ) * P.T) + P.T := by
      push_cast; ring
    rw [heq, hf x hx _, ih]
  | pred n ih =>
    have heq : t + ((-↑n : ℤ) : ℝ) * P.T = (t + (((-↑n - 1 : ℤ) : ℝ) * P.T)) + P.T := by
      push_cast; ring
    have h1 := hf x hx (t + (((-↑n - 1 : ℤ) : ℝ) * P.T))
    rw [← heq] at h1
    exact h1.symm.trans ih

private lemma d3_periodic_shift_Icc {T : ℝ} (hT : 0 < T) (t : ℝ) :
    ∃ k : ℤ, t - (k : ℝ) * T ∈ Icc 0 T := by
  let k : ℤ := ⌊t / T⌋
  refine ⟨k, ?_⟩
  have h1 : (k : ℝ) * T ≤ t := by
    have := mul_le_mul_of_nonneg_right (Int.floor_le (t / T)) hT.le
    rwa [div_mul_cancel₀ _ hT.ne'] at this
  have h2 : t < ((k : ℝ) + 1) * T := by
    have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / T)) hT
    rwa [div_mul_cancel₀ _ hT.ne'] at this
  exact ⟨by linarith, by linarith⟩

theorem d3Seq_tendsto_uniform_closedStrip {P : EquationData} {E ε : ℝ} {α β : Field}
    (hs : SideSmoothInputs P E ε) (hb : OrderedBarrierPair P ε α β)
    (c : D3Constants P E ε α β) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p ∈ closedStrip,
      |d3Seq hs hb c n p.1 p.2 - d3Lim hs hb c p.1 p.2| ≤ δ := by
  let L_H := mildMapHolderConst c + 1
  have hLH_nn : 0 ≤ mildMapHolderConst c := by
    dsimp [mildMapHolderConst]
    have := c.Mdx_nn; have := c.Mdt_nn; have := c.Md_nn
    have := c.Umax_nn; have := c.bounds.N_nn; have := c.bounds.M_nn; have := c.K_lam_nn
    positivity [c.lam_pos.le]
  have hLH : 0 < L_H := by linarith
  let s : ℝ := δ / (3 * L_H)
  have hs_pos : 0 < s := by positivity
  let ρ : ℝ := min (s ^ 2 / 2) ((s ^ 2 / 2) ^ 2)
  have hρ_pos : 0 < ρ := by positivity
  let Q : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc 0 P.T
  have hQ_cpt : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hQ_sub : Q ⊆ closedStrip := fun q hq => ⟨hq.1, mem_univ _⟩
  have hcover : Q ⊆ ⋃ q ∈ Q, Metric.ball q ρ := fun q hq =>
    mem_biUnion hq (Metric.mem_ball_self hρ_pos)
  obtain ⟨t_cov, ht_Q, ht_fin, ht_sub⟩ := hQ_cpt.elim_finite_subcover_image
    (fun q _ => Metric.isOpen_ball) hcover
  let tf : Finset (ℝ × ℝ) := ht_fin.toFinset
  have h_pt : ∀ q : ℝ × ℝ, q ∈ tf → ∃ Nq : ℕ, ∀ n ≥ Nq,
      |d3Seq hs hb c n q.1 q.2 - d3Lim hs hb c q.1 q.2| ≤ δ / 3 := by
    intro q hq
    have hq_mem : q ∈ closedStrip := hQ_sub (ht_Q (ht_fin.mem_toFinset.mp hq))
    have htend := (Metric.tendsto_atTop.mp (d3Lim_tendsto hs hb c hq_mem)) (δ / 3) (by positivity)
    obtain ⟨Nq, hNq⟩ := htend
    exact ⟨Nq, fun n hn => by rw [← Real.dist_eq]; exact (hNq n hn).le⟩
  choose Nq hNq using fun q (hq : q ∈ tf) => h_pt q hq
  let N : ℕ := 1 + tf.sup (fun q => if hq : q ∈ tf then Nq q hq else 0)
  refine ⟨N, fun n hn p hp => ?_⟩
  obtain ⟨k, hk⟩ := d3_periodic_shift_Icc hs.geometry.period_pos p.2
  let r : ℝ := p.2 - (k : ℝ) * P.T
  have hr_eq : p.2 = r + (k : ℝ) * P.T := by dsimp [r]; ring
  have hp'_Q : (p.1, r) ∈ Q := ⟨hp.1, hk⟩
  have hp'_strip : (p.1, r) ∈ closedStrip := hQ_sub hp'_Q
  obtain ⟨q, hq_t, hq_ball⟩ := mem_iUnion₂.mp (ht_sub hp'_Q)
  have hq_tf : q ∈ tf := ht_fin.mem_toFinset.mpr hq_t
  have hq_strip : q ∈ closedStrip := hQ_sub (ht_Q hq_t)
  have hdist_par : (parabolicDist (p.1, r) q) ^ (1 / 2 : ℝ) ≤ s := by
    rw [Metric.mem_ball, Prod.dist_eq] at hq_ball
    have h1 : |(p.1, r).1 - q.1| < s ^ 2 / 2 := by
      have := (max_lt_iff.mp (hq_ball.trans_le (min_le_left _ _))).1
      simpa [Real.dist_eq] using this
    have h2 : |(p.1, r).2 - q.2| < (s ^ 2 / 2) ^ 2 := by
      have := (max_lt_iff.mp (hq_ball.trans_le (min_le_right _ _))).2
      simpa [Real.dist_eq] using this
    have hsq : Real.sqrt |(p.1, r).2 - q.2| < s ^ 2 / 2 := by
      have := Real.sqrt_lt_sqrt (abs_nonneg _) h2
      rwa [Real.sqrt_sq (by positivity)] at this
    have hpd_lt : parabolicDist (p.1, r) q < s ^ 2 := by
      dsimp [parabolicDist]; linarith
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_sqrt hpd_lt.le).trans_eq (Real.sqrt_sq hs_pos.le)
  have hn1 : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  rcases hn1 with ⟨m, rfl⟩
  have h_mod_seq : |d3Seq hs hb c (m + 1) p.1 r - d3Seq hs hb c (m + 1) q.1 q.2| ≤ δ / 3 := by
    have h1 := d3Seq_uniform_parabolicHolder hs hb c m (p.1, r) hp'_strip q hq_strip
    have hpd_nn : 0 ≤ parabolicDist (p.1, r) q := add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
    calc |d3Seq hs hb c (m + 1) p.1 r - d3Seq hs hb c (m + 1) q.1 q.2|
        ≤ mildMapHolderConst c * (parabolicDist (p.1, r) q) ^ (1 / 2 : ℝ) := h1
      _ ≤ L_H * s := mul_le_mul (by linarith) hdist_par (Real.rpow_nonneg hpd_nn _) hLH.le
      _ = δ / 3 := by dsimp [s]; field_simp [hLH.ne']
  have h_mod_lim : |d3Lim hs hb c q.1 q.2 - d3Lim hs hb c p.1 r| ≤ δ / 3 := by
    rw [abs_sub_comm]
    have h1 := d3Lim_parabolicHolder hs hb c (p.1, r) hp'_strip q hq_strip
    have hpd_nn : 0 ≤ parabolicDist (p.1, r) q := add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
    calc |d3Lim hs hb c p.1 r - d3Lim hs hb c q.1 q.2|
        ≤ mildMapHolderConst c * (parabolicDist (p.1, r) q) ^ (1 / 2 : ℝ) := h1
      _ ≤ L_H * s := mul_le_mul (by linarith) hdist_par (Real.rpow_nonneg hpd_nn _) hLH.le
      _ = δ / 3 := by dsimp [s]; field_simp [hLH.ne']
  have hNq_le : Nq q hq_tf ≤ m + 1 := by
    have hsup : (if hq : q ∈ tf then Nq q hq else 0) ≤
        tf.sup (fun w => if hw : w ∈ tf then Nq w hw else 0) :=
      Finset.le_sup (f := fun w => if hw : w ∈ tf then Nq w hw else 0) hq_tf
    simp only [hq_tf, ↓reduceDIte] at hsup
    omega
  have h_pt_q : |d3Seq hs hb c (m + 1) q.1 q.2 - d3Lim hs hb c q.1 q.2| ≤ δ / 3 :=
    hNq q hq_tf (m + 1) hNq_le
  have hper_seq : d3Seq hs hb c (m + 1) p.1 p.2 = d3Seq hs hb c (m + 1) p.1 r := by
    conv_lhs => rw [hr_eq]
    exact d3_periodic_zmul (d3Seq_admissible hs hb c (m + 1)).periodic hp.1 r k
  have hper_lim : d3Lim hs hb c p.1 p.2 = d3Lim hs hb c p.1 r := by
    conv_lhs => rw [hr_eq]
    exact d3_periodic_zmul (d3Lim_periodic hs hb c) hp.1 r k
  rw [hper_seq, hper_lim]
  have htri1 := abs_sub_le (d3Seq hs hb c (m + 1) p.1 r) (d3Seq hs hb c (m + 1) q.1 q.2)
    (d3Lim hs hb c p.1 r)
  have htri2 := abs_sub_le (d3Seq hs hb c (m + 1) q.1 q.2) (d3Lim hs hb c q.1 q.2)
    (d3Lim hs hb c p.1 r)
  linarith

theorem d3Lim_eq_mildMap {P : EquationData} {E ε : ℝ} {α β : Field}
    (hs : SideSmoothInputs P E ε) (hb : OrderedBarrierPair P ε α β)
    (c : D3Constants P E ε α β) :
    Set.EqOn (Function.uncurry (d3Lim hs hb c))
      (Function.uncurry (mildMap hs c (d3Lim_admissible hs hb c))) closedStrip := by
  intro p hp
  change d3Lim hs hb c p.1 p.2 = mildMap hs c (d3Lim_admissible hs hb c) p.1 p.2
  apply eq_of_abs_sub_nonpos
  refine le_of_forall_pos_le_add fun ε₀ hε₀ => ?_
  rw [zero_add]
  let L_lip := mildMapLipConst c
  have hL0 : 0 ≤ L_lip := by
    change 0 ≤ mildMapLipConst c
    unfold mildMapLipConst
    have := c.bounds.Lk_nn; have := c.bounds.Lb_nn; have := c.Mdx_nn; have := c.K_lam_nn
    positivity [c.lam_pos.le]
  let δ : ℝ := ε₀ / (1 + L_lip)
  have hδ : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := d3Seq_tendsto_uniform_closedStrip hs hb c hδ
  have hS_ne : (closedStrip : Set (ℝ × ℝ)).Nonempty :=
    ⟨(0, 0), ⟨⟨by norm_num, by norm_num⟩, mem_univ 0⟩⟩
  have h_sup : stripSupNorm (fun x t => d3Seq hs hb c N x t - d3Lim hs hb c x t) closedStrip ≤ δ :=
    stripSupNorm_le hS_ne hδ.le fun q hq => hN N le_rfl q hq
  have h_lip := mildMap_strip_lipschitz hs c (d3Seq_admissible hs hb c N)
    (d3Lim_admissible hs hb c) p.1 p.2
  have h_step : |d3Lim hs hb c p.1 p.2 - d3Seq hs hb c (N + 1) p.1 p.2| ≤ δ := by
    rw [abs_sub_comm]; exact hN (N + 1) (by omega) p hp
  have h_tri := abs_sub_le (d3Lim hs hb c p.1 p.2) (d3Seq hs hb c (N + 1) p.1 p.2)
    (mildMap hs c (d3Lim_admissible hs hb c) p.1 p.2)
  change |d3Seq hs hb c (N + 1) p.1 p.2 - mildMap hs c (d3Lim_admissible hs hb c) p.1 p.2| ≤
      L_lip * stripSupNorm (fun x t => d3Seq hs hb c N x t - d3Lim hs hb c x t) closedStrip at h_lip
  have h_mul : L_lip * stripSupNorm (fun x t => d3Seq hs hb c N x t - d3Lim hs hb c x t) closedStrip ≤
      L_lip * δ := mul_le_mul_of_nonneg_left h_sup hL0
  have h_sum : δ + L_lip * δ = ε₀ := by dsimp [δ]; field_simp [(by linarith : 1 + L_lip ≠ 0)]
  linarith

theorem d3Lim_periodicSolution {P : EquationData} {E ε : ℝ} {α β : Field}
    (hs : SideSmoothInputs P E ε) (hb : OrderedBarrierPair P ε α β)
    (c : D3Constants P E ε α β) :
    PeriodicSolution P ε (d3Lim hs hb c) := by
  let u := d3Lim hs hb c
  let u_adm := d3Lim_admissible hs hb c
  let u_loc := d3Lim_localHolder hs hb c
  let w := mildMap hs c u_adm
  have hw_lin := mildMap_linPeriodic hs c u_adm u_loc
  have heq : Set.EqOn (Function.uncurry u) (Function.uncurry w) closedStrip :=
    d3Lim_eq_mildMap hs hb c
  have h_dx_open : ∀ p ∈ openStrip, HasDerivAt (fun x => u x p.2) (dx w p.1 p.2) p.1 := by
    intro p hp
    refine (hw_lin.spatial.has_dx p hp).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hp.1] with x hx
    exact heq (x := (x, p.2)) ⟨⟨hx.1.le, hx.2.le⟩, mem_univ p.2⟩
  have h_dx_eq : ∀ p ∈ openStrip, dx u p.1 p.2 = dx w p.1 p.2 :=
    fun p hp => (h_dx_open p hp).deriv
  have h_sp : SpatialC1On u openStrip :=
    { continuous := u_adm.continuous.mono fun _ hp => ⟨⟨hp.1.1.le, hp.1.2.le⟩, mem_univ _⟩
      has_dx := fun p hp => (h_dx_open p hp).congr_deriv (h_dx_eq p hp).symm
      continuous_dx := hw_lin.spatial.continuous_dx.congr fun p hp => h_dx_eq p hp }
  have mk_par : ∀ {S : Set (ℝ × ℝ)}, IsOpen S → S ⊆ openStrip →
      ParabolicC21On w S →
      ParabolicC21On u S ∧
      (∀ p ∈ S, dxx u p.1 p.2 = dxx w p.1 p.2) ∧
      (∀ p ∈ S, dt u p.1 p.2 = dt w p.1 p.2) := by
    intro S hS_open hS_sub hw_par
    have hdxx_at : ∀ p ∈ S, HasDerivAt (fun x => dx u x p.2) (dxx w p.1 p.2) p.1 := by
      intro p hp
      obtain ⟨ρ, hρ_pos, hball⟩ := Metric.isOpen_iff.mp hS_open p hp
      refine (hw_par.has_dxx p hp).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ : p.1 ∈ Ioo (p.1 - ρ) (p.1 + ρ))] with x hx
      have hq : (x, p.2) ∈ Metric.ball p ρ := by
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
        exact max_lt (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]) hρ_pos
      exact h_dx_eq (x, p.2) (hS_sub (hball hq))
    have hdxx_eq : ∀ p ∈ S, dxx u p.1 p.2 = dxx w p.1 p.2 := fun p hp => (hdxx_at p hp).deriv
    have hdt_at : ∀ p ∈ S, HasDerivAt (fun t => u p.1 t) (dt w p.1 p.2) p.2 := fun p hp => by
      have hp1 : p.1 ∈ Icc (-1 : ℝ) 1 := ⟨(hS_sub hp).1.1.le, (hS_sub hp).1.2.le⟩
      refine (hw_par.has_dt p hp).congr_of_eventuallyEq ?_
      exact Eventually.of_forall fun t => heq (x := (p.1, t)) ⟨hp1, mem_univ t⟩
    have hdt_eq : ∀ p ∈ S, dt u p.1 p.2 = dt w p.1 p.2 := fun p hp => (hdt_at p hp).deriv
    refine ⟨⟨⟨h_sp.continuous.mono hS_sub, fun p hp => h_sp.has_dx p (hS_sub hp),
          h_sp.continuous_dx.mono hS_sub⟩,
        fun p hp => (hdxx_at p hp).congr_deriv (hdxx_eq p hp).symm,
        fun p hp => (hdt_at p hp).congr_deriv (hdt_eq p hp).symm,
        hw_par.continuous_dxx.congr fun p hp => hdxx_eq p hp,
        hw_par.continuous_dt.congr fun p hp => hdt_eq p hp⟩,
      hdxx_eq, hdt_eq⟩
  obtain ⟨hu_pm, hdxx_m, hdt_m⟩ := mk_par (leftOpen_isOpen hs.geometry)
    (leftOpen_subset_openStrip hs.geometry) hw_lin.parabolic_m
  obtain ⟨hu_pp, hdxx_p, hdt_p⟩ := mk_par (rightOpen_isOpen hs.geometry)
    (rightOpen_subset_openStrip hs.geometry) hw_lin.parabolic_p
  refine
    { geometry := hs.geometry
      eps_pos := hs.eps_pos
      continuous := u_adm.continuous
      range := u_adm.range
      periodic := u_adm.periodic
      spatial := h_sp
      parabolic_m := hu_pm
      parabolic_p := hu_pp
      equation_m := fun p hp => by
        have hp_open := leftOpen_subset_openStrip hs.geometry hp
        have hp_strip : p ∈ closedStrip := ⟨⟨hp_open.1.1.le, hp_open.1.2.le⟩, mem_univ _⟩
        have heqw : w p.1 p.2 = u p.1 p.2 := (heq (x := p) hp_strip).symm
        have heq_m := hw_lin.equation_m p hp
        dsimp [d3Bm, d3Hm, d3Km] at heq_m
        dsimp [physicalResidual]
        change ε * (dxx u p.1 p.2 - dt u p.1 p.2) -
          P.Am (u p.1 p.2) p.1 p.2 ε * dx u p.1 p.2 - P.fm (u p.1 p.2) p.1 p.2 ε = 0
        rw [hdt_m p hp, hdxx_m p hp, h_dx_eq p hp_open]
        have h1 : dxx w p.1 p.2 - dt w p.1 p.2 =
            (P.Am (u p.1 p.2) p.1 p.2 ε / ε) * dx w p.1 p.2 + c.lam * w p.1 p.2 -
            (c.lam * u p.1 p.2 - P.fm (u p.1 p.2) p.1 p.2 ε / ε) := by linarith
        rw [h1, heqw]
        field_simp [hs.eps_pos.ne']
        ring
      equation_p := fun p hp => by
        have hp_open := rightOpen_subset_openStrip hs.geometry hp
        have hp_strip : p ∈ closedStrip := ⟨⟨hp_open.1.1.le, hp_open.1.2.le⟩, mem_univ _⟩
        have heqw : w p.1 p.2 = u p.1 p.2 := (heq (x := p) hp_strip).symm
        have heq_p := hw_lin.equation_p p hp
        dsimp [d3Bp, d3Hp, d3Kp] at heq_p
        dsimp [physicalResidual]
        change ε * (dxx u p.1 p.2 - dt u p.1 p.2) -
          P.Ap (u p.1 p.2) p.1 p.2 ε * dx u p.1 p.2 - P.fp (u p.1 p.2) p.1 p.2 ε = 0
        rw [hdt_p p hp, hdxx_p p hp, h_dx_eq p hp_open]
        have h1 : dxx w p.1 p.2 - dt w p.1 p.2 =
            (P.Ap (u p.1 p.2) p.1 p.2 ε / ε) * dx w p.1 p.2 + c.lam * w p.1 p.2 -
            (c.lam * u p.1 p.2 - P.fp (u p.1 p.2) p.1 p.2 ε / ε) := by linarith
        rw [h1, heqw]
        field_simp [hs.eps_pos.ne']
        ring
      boundary_m := fun t =>
        (heq (x := (-1, t)) ⟨⟨le_rfl, by norm_num⟩, mem_univ t⟩).trans (hw_lin.boundary_m t)
      boundary_p := fun t =>
        (heq (x := (1, t)) ⟨⟨by norm_num, le_rfl⟩, mem_univ t⟩).trans (hw_lin.boundary_p t) }

theorem d3_complete : D3Target where
  periodic_exists_trapped P E ε α β hs hb hgrad := by
    let c := d3_constants hs hgrad
    exact ⟨d3Lim hs hb c, d3Lim_periodicSolution hs hb c, d3Lim_trapped hs hb c⟩

end Rev129PeriodicTransmission
