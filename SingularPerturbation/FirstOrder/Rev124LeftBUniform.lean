import SingularPerturbation.FirstOrder.Rev114Scalar
import SingularPerturbation.FirstOrder.Rev123LeftTaylor
import SingularPerturbation.FirstOrder.Rev15AllT
import SingularPerturbation.FirstOrder.Rev15Assemble

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
open Diplom DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstMatch DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.ThirdCoefficients DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.InterfaceJets DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.FiniteInterval DiplomPhysical.Pullback.FiniteLayerTime
open ParameterDerivativeContract DiplomPhysical.Pullback.ProtoR4Fix
open DiplomPhysical.Pullback.ProtoR12 DiplomPhysical.Pullback.ProtoR26
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.Rev121LeftG2Decomp
open DiplomPhysical.Pullback.Rev122LeftUt2RegMxx
open DiplomPhysical.Pullback.Rev123LeftTaylor
namespace DiplomPhysical.Pullback.Rev124LeftBUniform
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem XSegmentStay_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : Rev15.StrictSideMargin P φm φp) :
    ∃ ε₀ > 0, ε₀ ≤ E ∧ ∀ t : ℝ, ∀ ε : ℝ, ∀ ξ : ℝ, ∀ s : ℝ,
      0 < ε → ξ < 0 → -1 < P.x0 t + ε * ξ → 0 < s → s ≤ ε → s ≤ ε₀ →
      (∀ r ∈ Icc 0 (Qm ξ t), φm (P.x0 t + s * ξ) t + r ∈ Icc P.stateLo P.stateHi) ∧
      (∀ r ∈ Icc 0 (Qm ξ t), φm (P.x0 t) t + r ∈ Icc P.stateLo P.stateHi) := by
  obtain ⟨M, hM, δ, hδ, ρ, hρ, hfn⟩ := DiplomPhysical.Pullback.Rev15.far_near_all_t_left
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  refine ⟨min E (δ / M), lt_min i.hE (div_pos hδ hM), min_le_left _ _,
    fun t ε ξ s hε hξ hX hs hse hs0 => ?_⟩
  have hsM : s * M ≤ δ := by
    have hsδ : s ≤ δ / M := hs0.trans (min_le_right _ _)
    rw [le_div_iff₀ hM] at hsδ
    linarith
  have hsξ_ge : ε * ξ ≤ s * ξ := mul_le_mul_of_nonpos_right hse hξ.le
  have hXmem : P.x0 t + s * ξ ∈ Icc (-1 : ℝ) (P.x0 t) :=
    ⟨by linarith, by nlinarith [mul_neg_of_pos_of_neg hs hξ]⟩
  have hcov : ξ ≤ -M ∨ |(P.x0 t + s * ξ) - P.x0 t| ≤ δ :=
    DiplomPhysical.Pullback.Rev15.coverage_left P t (s := s) (ε := s) hM hs le_rfl hsM hξ.le
  have hXmargin := hfn t (P.x0 t + s * ξ) hXmem ξ hξ.le hcov
  have hamargin := hfn t (P.x0 t) ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩ ξ hξ.le
    (Or.inr (by simp only [sub_self, abs_zero]; exact hδ.le))
  have hQpos : 0 < Qm ξ t := ((q.L t).amplitude ξ hξ.le).1
  have hp : φm (P.x0 t + s * ξ) t ∈ Icc P.stateLo P.stateHi := i.h.range_m (P.x0 t + s * ξ, t) hXmem
  have he : φm (P.x0 t) t ∈ Icc P.stateLo P.stateHi :=
    i.h.range_m (P.x0 t, t) ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩
  have hconv : Convex ℝ (Icc P.stateLo P.stateHi) := convex_Icc P.stateLo P.stateHi
  constructor
  · intro r hr
    let θ : ℝ := r / Qm ξ t
    have ht : θ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hr.1 hQpos.le, (div_le_one hQpos).2 hr.2⟩
    have hpq : φm (P.x0 t + s * ξ) t + Qm ξ t ∈ Icc P.stateLo P.stateHi :=
      ⟨by linarith [hXmargin.1], by linarith [hXmargin.2]⟩
    have hmem := hconv.add_smul_mem hp hpq ht
    have heq : φm (P.x0 t + s * ξ) t + θ • Qm ξ t = φm (P.x0 t + s * ξ) t + r := by
      simp only [θ, smul_eq_mul]
      rw [div_mul_cancel₀ r hQpos.ne']
    rwa [heq] at hmem
  · intro r hr
    let θ : ℝ := r / Qm ξ t
    have ht : θ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hr.1 hQpos.le, (div_le_one hQpos).2 hr.2⟩
    have heq0 : φm (P.x0 t) t + Qm ξ t ∈ Icc P.stateLo P.stateHi :=
      ⟨by linarith [hamargin.1], by linarith [hamargin.2]⟩
    have hmem := hconv.add_smul_mem he heq0 ht
    have heq : φm (P.x0 t) t + θ • Qm ξ t = φm (P.x0 t) t + r := by
      simp only [θ, smul_eq_mul]
      rw [div_mul_cancel₀ r hQpos.ne']
    rwa [heq] at hmem
noncomputable def euL : BoxPoint := (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ))
noncomputable def cuL (P : EquationData) (E : ℝ) (A : Coeff) (p : BoxPoint) : ℝ :=
  direction (KboxL P E) (full A) euL p
private theorem cuL_diff_bound (i : Inputs P φm φp p₀ E) (A : Coeff)
    (hA : ContDiffOn ℝ 2 (full A) (KboxL P E)) (H : ℝ)
    (hH : ∀ p ∈ KboxL P E, ∀ v w : BoxPoint,
      |direction (KboxL P E) (fun q => direction (KboxL P E) (full A) v q) w p|
        ≤ H * ‖v‖ * ‖w‖)
    (p0 p1 : BoxPoint)
    (hseg : ∀ θ ∈ Icc (0 : ℝ) 1, p0 + θ • (p1 - p0) ∈ KboxL P E) :
    |cuL P E A p1 - cuL P E A p0| ≤ H * ‖p1 - p0‖ := by
  let K := KboxL P E
  let G : BoxPoint → ℝ := cuL P E A
  let Δ : BoxPoint := p1 - p0
  have hl : P.stateLo < P.stateHi := state_interval_nondegenerate i.h
  have huK : UniqueDiffOn ℝ K :=
    ((uniqueDiffOn_Icc hl).prod (uniqueDiff_left i.h.geometry (i.hx.of_le (by norm_num)))).prod
      (uniqueDiffOn_Icc i.hE)
  have hG : ContDiffOn ℝ 1 G K := by
    dsimp only [G, cuL, K, KboxL]
    exact direction_smooth (n := (1 : ℕ)) huK hA euL
  have hderiv : ∀ θ ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun θ => G (p0 + θ • Δ))
        (direction K G Δ (p0 + θ • Δ)) (Icc (0 : ℝ) 1) θ := by
    intro θ hθ
    have hγ : HasDerivWithinAt (fun θ : ℝ => p0 + θ • Δ) Δ (Icc (0 : ℝ) 1) θ := by
      have hid : HasDerivAt (fun x : ℝ => x) (1 : ℝ) θ := hasDerivAt_id θ
      have h : HasDerivAt (fun x : ℝ => x • Δ) Δ θ := by
        simpa only [one_smul] using hid.smul_const Δ
      simpa only using (h.const_add p0).hasDerivWithinAt
    have hGat : HasFDerivWithinAt G (fderivWithin ℝ G K (p0 + θ • Δ)) K (p0 + θ • Δ) :=
      (hG.differentiableOn one_ne_zero (p0 + θ • Δ) (hseg θ hθ)).hasFDerivWithinAt
    have hcomp := hGat.comp_hasDerivWithinAt (x := θ) hγ hseg
    simpa only [direction, G, Function.comp_def] using hcomp
  have hbound : ∀ θ ∈ Icc (0 : ℝ) 1, ‖direction K G Δ (p0 + θ • Δ)‖ ≤ H * ‖Δ‖ := by
    intro θ hθ
    have h := hH (p0 + θ • Δ) (hseg θ hθ) euL Δ
    rw [Real.norm_eq_abs]
    calc |direction K G Δ (p0 + θ • Δ)|
        ≤ H * ‖euL‖ * ‖Δ‖ := h
      _ = H * ‖Δ‖ := by norm_num [euL]
  have hMVT := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_Icc 0 1) (show (0 : ℝ) ∈ Icc 0 1 by norm_num) (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
  have hp1 : p0 + Δ = p1 := by dsimp only [Δ]; abel
  have hMVT' : ‖cuL P E A p1 - cuL P E A p0‖ ≤ H * ‖Δ‖ * ‖(1 : ℝ) - 0‖ := by
    simpa only [G, one_smul, zero_smul, add_zero, hp1] using hMVT
  rw [Real.norm_eq_abs] at hMVT'
  calc |cuL P E A p1 - cuL P E A p0| ≤ H * ‖Δ‖ * ‖(1 : ℝ) - 0‖ := hMVT'
    _ = H * ‖p1 - p0‖ := by simp only [Δ, sub_zero, norm_one, mul_one]
private theorem state_path_hasDerivWithinAt_left (_i : Inputs P φm φp p₀ E) (A : Coeff)
    (hA : ContDiffOn ℝ 2 (full A) (KboxL P E))
    (p X t qval : ℝ) {r : ℝ} (hr : r ∈ Icc 0 qval)
    (hseg : ∀ τ ∈ Icc 0 qval, ((p + τ, X, t), (0 : ℝ)) ∈ KboxL P E) :
    HasDerivWithinAt (fun τ : ℝ => A (p + τ) X t 0) (cuL P E A ((p + r, X, t), 0))
      (Icc 0 qval) r := by
  let K := KboxL P E
  have hγ0 : HasDerivAt (fun τ : ℝ => ((p + τ, X, t), (0 : ℝ))) euL r := by
    have h1 : HasDerivAt (fun τ : ℝ => p + τ) 1 r := (hasDerivAt_id r).const_add p
    have h2 : HasDerivAt (fun τ : ℝ => X) 0 r := hasDerivAt_const r X
    have h3 : HasDerivAt (fun τ : ℝ => t) 0 r := hasDerivAt_const r t
    have h4 : HasDerivAt (fun τ : ℝ => (0 : ℝ)) 0 r := hasDerivAt_const r (0 : ℝ)
    simpa only [euL] using ((h1.prodMk (h2.prodMk h3)).prodMk h4)
  have hγ : HasDerivWithinAt (fun τ : ℝ => ((p + τ, X, t), (0 : ℝ))) euL (Icc 0 qval) r :=
    hγ0.hasDerivWithinAt
  have hF : HasFDerivWithinAt (full A) (fderivWithin ℝ (full A) K ((p + r, X, t), 0)) K
      ((p + r, X, t), 0) :=
    (hA.differentiableOn (by norm_num : (2 : ℕ∞ω) ≠ 0) ((p + r, X, t), 0)
      (hseg r hr)).hasFDerivWithinAt
  exact hF.comp_hasDerivWithinAt (x := r) hγ hseg
private theorem JcL_bound_of_stay (i : Inputs P φm φp p₀ E) (A : Coeff)
    (hA : ContDiffOn ℝ 2 (full A) (KboxL P E))
    (pa : PeriodicData A P.stateLo P.stateHi E P.T (leftClosed P.x0)) :
    ∃ H ≥ 0, ∀ {p e X a t qval : ℝ}, X ∈ Icc (-1 : ℝ) a → a = P.x0 t → 0 ≤ qval →
      (∀ r ∈ Icc 0 qval, p + r ∈ Icc P.stateLo P.stateHi) →
      (∀ r ∈ Icc 0 qval, e + r ∈ Icc P.stateLo P.stateHi) →
      |(A (p + qval) X t 0 - A p X t 0) - (A (e + qval) a t 0 - A e a t 0)|
        ≤ H * (|p - e| + |X - a|) * qval := by
  obtain ⟨H, hH0, hH⟩ := hessian_uniform_bound_left (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) i A hA pa
  refine ⟨H, hH0, ?_⟩
  intro p e X a t qval hXmem ha hq0 hXstay hEstay
  let K := KboxL P E
  have hXlc : (X, t) ∈ leftClosed P.x0 := by
    refine ⟨hXmem.1, ?_⟩
    rw [← ha]; exact hXmem.2
  have hAlc : (a, t) ∈ leftClosed P.x0 := by
    rw [ha]; exact ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩
  have hsegX : ∀ r ∈ Icc 0 qval, ((p + r, X, t), (0 : ℝ)) ∈ K :=
    fun r hr => ⟨⟨hXstay r hr, hXlc⟩, ⟨le_rfl, i.hE.le⟩⟩
  have hsegE : ∀ r ∈ Icc 0 qval, ((e + r, a, t), (0 : ℝ)) ∈ K :=
    fun r hr => ⟨⟨hEstay r hr, hAlc⟩, ⟨le_rfl, i.hE.le⟩⟩
  have hF : ∀ r ∈ Icc 0 qval,
      HasDerivWithinAt (fun r : ℝ => A (p + r) X t 0 - A (e + r) a t 0)
        (cuL P E A ((p + r, X, t), 0) - cuL P E A ((e + r, a, t), 0)) (Icc 0 qval) r :=
    fun r hr =>
      (state_path_hasDerivWithinAt_left i A hA p X t qval hr hsegX).sub
      (state_path_hasDerivWithinAt_left i A hA e a t qval hr hsegE)
  have hbound : ∀ r ∈ Icc 0 qval,
      ‖cuL P E A ((p + r, X, t), 0) - cuL P E A ((e + r, a, t), 0)‖
        ≤ H * (|p - e| + |X - a|) := by
    intro r hr
    rw [Real.norm_eq_abs]
    have hseg : ∀ θ ∈ Icc (0 : ℝ) 1,
        ((e + r, a, t), (0 : ℝ)) + θ • (((p + r, X, t), (0 : ℝ)) - ((e + r, a, t), (0 : ℝ))) ∈ K := by
      intro θ hθ
      have h1 : 0 ≤ 1 - θ := by linarith [hθ.2]
      have hst0 := hEstay r hr
      have hst1 := hXstay r hr
      have hst : ((((e + r, a, t), (0 : ℝ)) +
          θ • (((p + r, X, t), (0 : ℝ)) - ((e + r, a, t), (0 : ℝ))))).1.1
          ∈ Icc P.stateLo P.stateHi := by
        change (e + r) + θ * ((p + r) - (e + r)) ∈ Icc P.stateLo P.stateHi
        constructor
        · nlinarith [mul_le_mul_of_nonneg_left hst0.1 h1, mul_le_mul_of_nonneg_left hst1.1 hθ.1]
        · nlinarith [mul_le_mul_of_nonneg_left hst0.2 h1, mul_le_mul_of_nonneg_left hst1.2 hθ.1]
      have hx : ((((e + r, a, t), (0 : ℝ)) +
          θ • (((p + r, X, t), (0 : ℝ)) - ((e + r, a, t), (0 : ℝ))))).1.2 ∈ leftClosed P.x0 := by
        change -1 ≤ a + θ * (X - a) ∧ a + θ * (X - a) ≤ P.x0 (t + θ * (t - t))
        simp only [sub_self, mul_zero, add_zero]
        rw [← ha]
        have ha1 : -1 ≤ a := by rw [ha]; exact (i.h.geometry.interface_inside t).1.le
        constructor
        · nlinarith [mul_le_mul_of_nonneg_left ha1 h1, mul_le_mul_of_nonneg_left hXmem.1 hθ.1]
        · nlinarith [mul_nonpos_of_nonneg_of_nonpos hθ.1 (sub_nonpos.mpr hXmem.2)]
      have he0 : ((((e + r, a, t), (0 : ℝ)) +
          θ • (((p + r, X, t), (0 : ℝ)) - ((e + r, a, t), (0 : ℝ))))).2 ∈ Icc 0 E := by
        change (0 : ℝ) + θ * (0 - 0) ∈ Icc 0 E
        simp only [sub_self, mul_zero, add_zero]
        exact ⟨le_rfl, i.hE.le⟩
      exact ⟨⟨hst, hx⟩, he0⟩
    have hcu := cuL_diff_bound i A hA H hH ((e + r, a, t), 0) ((p + r, X, t), 0) hseg
    have hnorm : ‖((p + r, X, t), (0 : ℝ)) - ((e + r, a, t), (0 : ℝ))‖ ≤ |p - e| + |X - a| := by
      have hdiff : ((p + r, X, t), (0 : ℝ)) - ((e + r, a, t), (0 : ℝ))
          = ((p - e, X - a, (0 : ℝ)), (0 : ℝ)) := by ext <;> simp
      rw [hdiff]
      exact Rev93.norm_box_le
        (le_add_of_nonneg_right (abs_nonneg _))
        (le_add_of_nonneg_left (abs_nonneg _))
        (by rw [abs_zero]; positivity)
        (by rw [abs_zero]; positivity)
    exact hcu.trans (mul_le_mul_of_nonneg_left hnorm hH0)
  have hMVT := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hF hbound
    (convex_Icc 0 qval) ⟨le_rfl, hq0⟩ ⟨hq0, le_rfl⟩
  have hval : (A (p + qval) X t 0 - A (e + qval) a t 0) - (A (p + 0) X t 0 - A (e + 0) a t 0)
      = (A (p + qval) X t 0 - A p X t 0) - (A (e + qval) a t 0 - A e a t 0) := by
    simp only [add_zero]; ring
  rw [Real.norm_eq_abs, hval] at hMVT
  simpa only [sub_zero, Real.norm_eq_abs, abs_of_nonneg hq0] using hMVT
theorem mixed_term_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : Rev15.StrictSideMargin P φm φp) (A : Coeff)
    (hA : ContDiffOn ℝ 2 (full A) (KboxL P E))
    (pa : PeriodicData A P.stateLo P.stateHi E P.T (leftClosed P.x0)) :
    ∃ C ≥ 0, ∃ ε₀ > 0, ε₀ ≤ E ∧
      ∀ t : ℝ, ∀ ε : ℝ, ∀ ξ : ℝ, ∀ s : ℝ,
        0 < ε → ε ≤ ε₀ → ξ < 0 → -1 < P.x0 t + ε * ξ → 0 < s → s ≤ ε →
        |s * ((A (φm (P.x0 t + s * ξ) t + Qm ξ t) (P.x0 t + s * ξ) t 0
                - A (φm (P.x0 t + s * ξ) t) (P.x0 t + s * ξ) t 0)
              - (A (φm (P.x0 t) t + Qm ξ t) (P.x0 t) t 0
                - A (φm (P.x0 t) t) (P.x0 t) t 0))| ≤ C * s ^ 2 := by
  obtain ⟨H, hH0, hJc⟩ := JcL_bound_of_stay (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) i A hA pa
  obtain ⟨Mφ, hMφ0, hMφ⟩ := phi_value_gap_left (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) i
  obtain ⟨εx, hεx, hεxE, hstay⟩ := XSegmentStay_left (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  obtain ⟨κ, hκ, hdec⟩ := DiplomPhysical.Pullback.HalfDecay.physical_profile_decay
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    i.h i.hx i.sAm i.sfm i.hum i.sAp i.sfp i.hup i.ip.1 i.ip.2 i.tr i.ph
  obtain ⟨Bp, hBp0, hBp⟩ := Rev96G2SecondOrder.poly_exp_bound hκ
  have hHL : 0 ≤ P.stateHi - P.stateLo := by linarith [state_interval_nondegenerate i.h]
  let C : ℝ := H * (Mφ + 1) * (P.stateHi - P.stateLo) * Bp
  refine ⟨C, by dsimp only [C]; positivity, εx, hεx, hεxE, ?_⟩
  intro t ε ξ s hε hεε hξ hX hs hse
  have hse_x : s ≤ εx := hse.trans hεε
  have hsξ_ge : ε * ξ ≤ s * ξ := mul_le_mul_of_nonpos_right hse hξ.le
  have hXmem : P.x0 t + s * ξ ∈ Icc (-1 : ℝ) (P.x0 t) :=
    ⟨by linarith, by nlinarith [mul_neg_of_pos_of_neg hs hξ]⟩
  have hstay' := hstay t ε ξ s hε hξ hX hs hse hse_x
  have hQpos : 0 < Qm ξ t := ((q.L t).amplitude ξ hξ.le).1
  have hJc' := hJc (p := φm (P.x0 t + s * ξ) t) (e := φm (P.x0 t) t)
    (X := P.x0 t + s * ξ) (a := P.x0 t) (t := t) (qval := Qm ξ t)
    hXmem rfl hQpos.le hstay'.1 hstay'.2
  have hphi : |φm (P.x0 t + s * ξ) t - φm (P.x0 t) t| ≤ Mφ * (s * |ξ|) := by
    have h := hMφ t (P.x0 t + s * ξ) hXmem
    have heq : P.x0 t - (P.x0 t + s * ξ) = s * |ξ| := by rw [abs_of_neg hξ]; ring
    rwa [heq] at h
  have hXa : |(P.x0 t + s * ξ) - P.x0 t| = s * |ξ| := by
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hs]
  have hQdec : Qm ξ t ≤ (P.stateHi - P.stateLo) * Real.exp (-κ * |ξ|) := by
    have h := (hdec t (fun z => Qm z t) (fun z => Qp z t) (q.L t) (q.R t)).1 ξ hξ.le
    rw [abs_of_pos hQpos] at h
    have hexp : κ * ξ = -κ * |ξ| := by rw [abs_of_neg hξ]; ring
    rwa [hexp] at h
  have hxi_exp : |ξ| * Real.exp (-κ * |ξ|) ≤ Bp := by
    have h1 : |ξ| ≤ 1 + |ξ| := by linarith
    exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans (hBp |ξ| (abs_nonneg ξ))
  rw [abs_mul, abs_of_pos hs]
  calc s * |(A (φm (P.x0 t + s * ξ) t + Qm ξ t) (P.x0 t + s * ξ) t 0
              - A (φm (P.x0 t + s * ξ) t) (P.x0 t + s * ξ) t 0)
            - (A (φm (P.x0 t) t + Qm ξ t) (P.x0 t) t 0
              - A (φm (P.x0 t) t) (P.x0 t) t 0)|
      ≤ s * (H * (|φm (P.x0 t + s * ξ) t - φm (P.x0 t) t| + |(P.x0 t + s * ξ) - P.x0 t|)
          * Qm ξ t) := mul_le_mul_of_nonneg_left hJc' hs.le
    _ ≤ s * (H * (Mφ * (s * |ξ|) + s * |ξ|) * ((P.stateHi - P.stateLo) * Real.exp (-κ * |ξ|))) := by
        refine mul_le_mul_of_nonneg_left ?_ hs.le
        refine mul_le_mul ?_ hQdec hQpos.le (by positivity)
        rw [hXa]
        exact mul_le_mul_of_nonneg_left (add_le_add hphi le_rfl) hH0
    _ = (H * (Mφ + 1) * (P.stateHi - P.stateLo)) * (|ξ| * Real.exp (-κ * |ξ|)) * s ^ 2 := by ring
    _ ≤ C * s ^ 2 := by
        dsimp only [C]
        have hcoeff : 0 ≤ H * (Mφ + 1) * (P.stateHi - P.stateLo) := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxi_exp hcoeff) (sq_nonneg s)
theorem UintFun_sub_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) (t ξ s : ℝ) :
    Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s
      - (φm (P.x0 t + s * ξ) t + Qm ξ t)
      = s * (regM P φm E (P.x0 t + s * ξ) t + QlayM P φm φp Qm Qp E 1 ξ t) := by
  rw [DiplomPhysical.Pullback.A1StateWindow.UintFun_actual_expand (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q t s]
  ring
theorem delta_coeff_bound_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : Rev15.StrictSideMargin P φm φp) (A : Coeff)
    (hA : ContDiffOn ℝ 2 (full A) (KboxL P E))
    (pa : PeriodicData A P.stateLo P.stateHi E P.T (leftClosed P.x0)) :
    ∃ C ≥ 0, ∃ ε₀ > 0, ε₀ ≤ E ∧
      ∀ t : ℝ, ∀ ε : ℝ, ∀ ξ : ℝ, ∀ s : ℝ,
        0 < ε → ε ≤ ε₀ → ξ < 0 → -1 < P.x0 t + ε * ξ → 0 < s → s ≤ ε →
        |full A ((Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s,
              P.x0 t + s * ξ, t), s)
          - full A ((φm (P.x0 t + s * ξ) t + Qm ξ t,
              P.x0 t + s * ξ, t), 0)| ≤ C * s := by
  obtain ⟨Cfd, hCfd0, hCfd⟩ := fderiv_uniform_bound_left (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) i A hA pa
  obtain ⟨R, hR0, hRb⟩ := Rev15.regM_uniform_bound (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) i
  obtain ⟨Q, hQ0, hQb⟩ := Rev15.Q1_uniform_bound_left (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q
  obtain ⟨εs, hεs, hεsE, hseg⟩ := segment_in_box_left (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  obtain ⟨εx, hεx, hεxE, hstay⟩ := XSegmentStay_left (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  refine ⟨Cfd * (R + Q + 1), by positivity, min εs εx, lt_min hεs hεx,
    (min_le_left _ _).trans hεsE, ?_⟩
  intro t ε ξ s hε hεε hξ hX hs hse
  have hεεs : ε ≤ εs := hεε.trans (min_le_left _ _)
  have hsεx : s ≤ εx := hse.trans (hεε.trans (min_le_right _ _))
  let X : ℝ := P.x0 t + s * ξ
  let pqq : ℝ := φm X t + Qm ξ t
  let u : ℝ := Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s
  let d : ℝ := u - pqq
  let K := KboxL P E
  let Δ : BoxPoint := ((d, 0, 0), s)
  have hsξ_ge : ε * ξ ≤ s * ξ := mul_le_mul_of_nonpos_right hse hξ.le
  have hXlo : -1 < X := by dsimp only [X]; linarith
  have hXhi : X < P.x0 t := by dsimp only [X]; nlinarith [mul_neg_of_pos_of_neg hs hξ]
  have hXmem : X ∈ Ioo (-1 : ℝ) (P.x0 t) := ⟨hXlo, hXhi⟩
  have hXlc : (X, t) ∈ leftClosed P.x0 := ⟨hXlo.le, hXhi.le⟩
  have hQpos : 0 < Qm ξ t := ((q.L t).amplitude ξ hξ.le).1
  have hstate0 : pqq ∈ Icc P.stateLo P.stateHi := by
    simpa only [pqq, X] using (hstay t ε ξ s hε hξ hX hs hse hsεx).1 (Qm ξ t) ⟨hQpos.le, le_rfl⟩
  have hZs : ZsL P φm φp Qm Qp E t ξ s ∈ K := by
    have h := hseg t ε ξ s hε hεεs hξ hX hs.le hse 1 ⟨by norm_num, le_rfl⟩
    simpa only [ZsL_eq_add, one_smul, K] using h
  have hstateU : u ∈ Icc P.stateLo P.stateHi := hZs.1.1
  have hsI : s ∈ Icc 0 E := hZs.2
  have hreg : |regM P φm E X t| ≤ R := hRb t X hXmem
  have hY : |QlayM P φm φp Qm Qp E 1 ξ t| ≤ Q := hQb t ξ hξ.le
  have hd_eq : d = s * (regM P φm E X t + QlayM P φm φp Qm Qp E 1 ξ t) :=
    UintFun_sub_left i q t ξ s
  have hd_abs : |d| ≤ s * (R + Q) := by
    rw [hd_eq, abs_mul, abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hreg hY)) hs.le
  have hΔnorm : ‖Δ‖ ≤ s * (R + Q + 1) := by
    dsimp only [Δ]
    exact Rev93.norm_box_le
      (hd_abs.trans (by nlinarith [hs]))
      (by rw [abs_zero]; positivity)
      (by rw [abs_zero]; positivity)
      (by rw [abs_of_pos hs]; nlinarith [hs, hR0, hQ0])
  have hpath : ∀ θ ∈ Icc (0 : ℝ) 1, ((pqq, X, t), (0 : ℝ)) + θ • Δ ∈ K := by
    intro θ hθ
    have h1 : 0 ≤ 1 - θ := by linarith [hθ.2]
    have hst : ((((pqq, X, t), (0 : ℝ)) + θ • Δ)).1.1 ∈ Icc P.stateLo P.stateHi := by
      change pqq + θ * (u - pqq) ∈ Icc P.stateLo P.stateHi
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left hstate0.1 h1, mul_le_mul_of_nonneg_left hstateU.1 hθ.1]
      · nlinarith [mul_le_mul_of_nonneg_left hstate0.2 h1, mul_le_mul_of_nonneg_left hstateU.2 hθ.1]
    have hx : ((((pqq, X, t), (0 : ℝ)) + θ • Δ)).1.2 ∈ leftClosed P.x0 := by
      change (X + θ * 0, t + θ * 0) ∈ leftClosed P.x0
      simpa only [mul_zero, add_zero] using hXlc
    have hε' : ((((pqq, X, t), (0 : ℝ)) + θ • Δ)).2 ∈ Icc 0 E := by
      change 0 + θ * s ∈ Icc 0 E
      rw [zero_add]
      exact ⟨mul_nonneg hθ.1 hs.le, by nlinarith [hθ.2, hsI.2, hs]⟩
    exact ⟨⟨hst, hx⟩, hε'⟩
  have hderiv : ∀ θ ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun θ : ℝ => full A (((pqq, X, t), (0 : ℝ)) + θ • Δ))
        (direction K (full A) Δ (((pqq, X, t), (0 : ℝ)) + θ • Δ)) (Icc (0 : ℝ) 1) θ := by
    intro θ hθ
    have hγ : HasDerivWithinAt (fun θ : ℝ => ((pqq, X, t), (0 : ℝ)) + θ • Δ) Δ
        (Icc (0 : ℝ) 1) θ := by
      have hid : HasDerivAt (fun x : ℝ => x) (1 : ℝ) θ := hasDerivAt_id θ
      have h : HasDerivAt (fun x : ℝ => x • Δ) Δ θ := by
        simpa only [one_smul] using hid.smul_const Δ
      simpa only using (h.const_add ((pqq, X, t), (0 : ℝ))).hasDerivWithinAt
    have hF : HasFDerivWithinAt (full A)
        (fderivWithin ℝ (full A) K (((pqq, X, t), (0 : ℝ)) + θ • Δ)) K
        (((pqq, X, t), (0 : ℝ)) + θ • Δ) :=
      (hA.differentiableOn (by norm_num : (2 : ℕ∞ω) ≠ 0) _ (hpath θ hθ)).hasFDerivWithinAt
    exact hF.comp_hasDerivWithinAt (x := θ) hγ hpath
  have hbound : ∀ θ ∈ Icc (0 : ℝ) 1,
      ‖direction K (full A) Δ (((pqq, X, t), (0 : ℝ)) + θ • Δ)‖ ≤ Cfd * (R + Q + 1) * s := by
    intro θ hθ
    calc ‖direction K (full A) Δ (((pqq, X, t), (0 : ℝ)) + θ • Δ)‖
        = ‖fderivWithin ℝ (full A) K (((pqq, X, t), (0 : ℝ)) + θ • Δ) Δ‖ := rfl
      _ ≤ ‖fderivWithin ℝ (full A) K (((pqq, X, t), (0 : ℝ)) + θ • Δ)‖ * ‖Δ‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ Cfd * ‖Δ‖ := mul_le_mul_of_nonneg_right (hCfd _ (hpath θ hθ)) (norm_nonneg _)
      _ ≤ Cfd * (s * (R + Q + 1)) := mul_le_mul_of_nonneg_left hΔnorm hCfd0
      _ = Cfd * (R + Q + 1) * s := by ring
  have hMVT := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_Icc 0 1) (show (0 : ℝ) ∈ Icc 0 1 by norm_num) (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
  have hend1 : ((pqq, X, t), (0 : ℝ)) + (1 : ℝ) • Δ = ((u, X, t), s) := by
    ext <;> simp [Δ, d]
  have hend0 : ((pqq, X, t), (0 : ℝ)) + (0 : ℝ) • Δ = ((pqq, X, t), (0 : ℝ)) := by
    simp
  rw [hend1, hend0, Real.norm_eq_abs] at hMVT
  simpa only [sub_zero, Real.norm_eq_abs, abs_one, mul_one] using hMVT
theorem A0L_AX0L_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : Rev15.StrictSideMargin P φm φp) :
    ∃ C ≥ 0, ∃ ε₀ > 0, ε₀ ≤ E ∧
      ∀ t ε ξ s, 0 < ε → ε ≤ ε₀ → ξ < 0 → -1 < P.x0 t + ε * ξ → 0 < s → s ≤ ε →
        |A0L P φm Qm t ξ - P.Am (φm (P.x0 t + s * ξ) t + Qm ξ t) (P.x0 t + s * ξ) t 0|
          ≤ C * (s * |ξ|) := by
  obtain ⟨Cfd, hCfd0, hCfd⟩ := fderiv_uniform_bound_left (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) i P.Am i.hAm i.pAm
  obtain ⟨Mφ, hMφ0, hMφ⟩ := phi_value_gap_left (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) i
  obtain ⟨εx, hεx, hεxE, hstay⟩ := XSegmentStay_left (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  refine ⟨Cfd * (Mφ + 1), by positivity, εx, hεx, hεxE, ?_⟩
  intro t ε ξ s hε hεε hξ hX hs hse
  let a : ℝ := P.x0 t
  let X : ℝ := a + s * ξ
  let e : ℝ := φm a t
  let p : ℝ := φm X t
  let qq : ℝ := Qm ξ t
  let K := KboxL P E
  let Δ : BoxPoint := ((p - e, X - a, 0), 0)
  have hsξ_ge : ε * ξ ≤ s * ξ := mul_le_mul_of_nonpos_right hse hξ.le
  have hXlo : -1 < X := by dsimp only [X, a]; linarith
  have hXhi : X < a := by dsimp only [X, a]; nlinarith [mul_neg_of_pos_of_neg hs hξ]
  have hXmem : X ∈ Icc (-1 : ℝ) a := ⟨hXlo.le, hXhi.le⟩
  have hQpos : 0 < qq := ((q.L t).amplitude ξ hξ.le).1
  have hsεx : s ≤ εx := hse.trans hεε
  have hstay' := hstay t ε ξ s hε hξ hX hs hse hsεx
  have heq : e + qq ∈ Icc P.stateLo P.stateHi := hstay'.2 qq ⟨hQpos.le, le_rfl⟩
  have hpq : p + qq ∈ Icc P.stateLo P.stateHi := hstay'.1 qq ⟨hQpos.le, le_rfl⟩
  have hpe : |p - e| ≤ Mφ * (s * |ξ|) := by
    have h := hMφ t X hXmem
    have heq' : a - X = s * |ξ| := by dsimp only [X, a]; rw [abs_of_neg hξ]; ring
    rwa [heq'] at h
  have hXa : |X - a| = s * |ξ| := by
    dsimp only [X]; rw [add_sub_cancel_left, abs_mul, abs_of_pos hs]
  have hΔnorm : ‖Δ‖ ≤ (Mφ + 1) * (s * |ξ|) := by
    dsimp only [Δ]
    exact Rev93.norm_box_le
      (hpe.trans (by nlinarith [mul_nonneg hs.le (abs_nonneg ξ)]))
      (by rw [hXa]; nlinarith [hMφ0, mul_nonneg hs.le (abs_nonneg ξ)])
      (by rw [abs_zero]; positivity)
      (by rw [abs_zero]; positivity)
  have hpath : ∀ θ ∈ Icc (0 : ℝ) 1, ((e + qq, a, t), (0 : ℝ)) + θ • Δ ∈ K := by
    intro θ hθ
    have h1 : 0 ≤ 1 - θ := by linarith [hθ.2]
    have hst : ((((e + qq, a, t), (0 : ℝ)) + θ • Δ)).1.1 ∈ Icc P.stateLo P.stateHi := by
      change (e + qq) + θ * (p - e) ∈ Icc P.stateLo P.stateHi
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left heq.1 h1, mul_le_mul_of_nonneg_left hpq.1 hθ.1]
      · nlinarith [mul_le_mul_of_nonneg_left heq.2 h1, mul_le_mul_of_nonneg_left hpq.2 hθ.1]
    have hx : ((((e + qq, a, t), (0 : ℝ)) + θ • Δ)).1.2 ∈ leftClosed P.x0 := by
      change -1 ≤ a + θ * (X - a) ∧ a + θ * (X - a) ≤ P.x0 (t + θ * 0)
      rw [mul_zero, add_zero]
      have ha1 : -1 ≤ a := (i.h.geometry.interface_inside t).1.le
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left ha1 h1, mul_le_mul_of_nonneg_left hXlo.le hθ.1]
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos hθ.1 (sub_nonpos.mpr hXhi.le)]
    have he' : ((((e + qq, a, t), (0 : ℝ)) + θ • Δ)).2 ∈ Icc 0 E := by
      change (0 : ℝ) + θ * 0 ∈ Icc 0 E
      simp only [mul_zero, add_zero]
      exact ⟨le_rfl, i.hE.le⟩
    exact ⟨⟨hst, hx⟩, he'⟩
  have hderiv : ∀ θ ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun θ : ℝ => full P.Am (((e + qq, a, t), (0 : ℝ)) + θ • Δ))
        (direction K (full P.Am) Δ (((e + qq, a, t), (0 : ℝ)) + θ • Δ)) (Icc (0 : ℝ) 1) θ := by
    intro θ hθ
    have hγ : HasDerivWithinAt (fun θ : ℝ => ((e + qq, a, t), (0 : ℝ)) + θ • Δ) Δ
        (Icc (0 : ℝ) 1) θ := by
      have hid : HasDerivAt (fun x : ℝ => x) (1 : ℝ) θ := hasDerivAt_id θ
      have h : HasDerivAt (fun x : ℝ => x • Δ) Δ θ := by
        simpa only [one_smul] using hid.smul_const Δ
      simpa only using (h.const_add ((e + qq, a, t), (0 : ℝ))).hasDerivWithinAt
    have hF : HasFDerivWithinAt (full P.Am)
        (fderivWithin ℝ (full P.Am) K (((e + qq, a, t), (0 : ℝ)) + θ • Δ)) K
        (((e + qq, a, t), (0 : ℝ)) + θ • Δ) :=
      (i.hAm.differentiableOn (by norm_num : (2 : ℕ∞ω) ≠ 0) _ (hpath θ hθ)).hasFDerivWithinAt
    exact hF.comp_hasDerivWithinAt (x := θ) hγ hpath
  have hbound : ∀ θ ∈ Icc (0 : ℝ) 1,
      ‖direction K (full P.Am) Δ (((e + qq, a, t), (0 : ℝ)) + θ • Δ)‖
        ≤ Cfd * (Mφ + 1) * (s * |ξ|) := by
    intro θ hθ
    calc ‖direction K (full P.Am) Δ (((e + qq, a, t), (0 : ℝ)) + θ • Δ)‖
        = ‖fderivWithin ℝ (full P.Am) K (((e + qq, a, t), (0 : ℝ)) + θ • Δ) Δ‖ := rfl
      _ ≤ ‖fderivWithin ℝ (full P.Am) K (((e + qq, a, t), (0 : ℝ)) + θ • Δ)‖ * ‖Δ‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ Cfd * ‖Δ‖ := mul_le_mul_of_nonneg_right (hCfd _ (hpath θ hθ)) (norm_nonneg _)
      _ ≤ Cfd * ((Mφ + 1) * (s * |ξ|)) := mul_le_mul_of_nonneg_left hΔnorm hCfd0
      _ = Cfd * (Mφ + 1) * (s * |ξ|) := by ring
  have hMVT := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_Icc 0 1) (show (0 : ℝ) ∈ Icc 0 1 by norm_num) (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
  have hend1 : ((e + qq, a, t), (0 : ℝ)) + (1 : ℝ) • Δ = ((p + qq, X, t), (0 : ℝ)) := by
    ext <;> simp [Δ]
    ring
  have hend0 : ((e + qq, a, t), (0 : ℝ)) + (0 : ℝ) • Δ = ((e + qq, a, t), (0 : ℝ)) := by
    simp
  rw [hend1, hend0, Real.norm_eq_abs] at hMVT
  rw [abs_sub_comm]
  simpa only [A0L, full, a, X, e, p, qq, sub_zero, Real.norm_eq_abs, abs_one, mul_one] using hMVT
theorem layer_coeff_gap_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C ≥ 0, ∃ κ > 0, ∀ t : ℝ, ∀ ξ : ℝ, ξ < 0 →
      |A0L P φm Qm t ξ - P.Am (φm (P.x0 t) t) (P.x0 t) t 0| ≤ C * Real.exp (-κ * |ξ|) ∧
      |P.fm (φm (P.x0 t) t + Qm ξ t) (P.x0 t) t 0 - P.fm (φm (P.x0 t) t) (P.x0 t) t 0|
        ≤ C * Real.exp (-κ * |ξ|) := by
  have hl : P.stateLo < P.stateHi := state_interval_nondegenerate i.h
  obtain ⟨_, _, L1, hL1, hAlip⟩ := ProtoR42.coeff_lip hl i.hE i.h.geometry.period_pos
    (ProtoR42.leftClosed_isClosed i) (uniqueDiff_left i.h.geometry (i.hx.of_le (by norm_num)))
    (ProtoR42.leftClosed_shift i) (ProtoR42.leftClosed_sub_box i)
    (i.hAm.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)) i.pAm
  obtain ⟨_, _, L2, hL2, hFlip⟩ := ProtoR42.coeff_lip hl i.hE i.h.geometry.period_pos
    (ProtoR42.leftClosed_isClosed i) (uniqueDiff_left i.h.geometry (i.hx.of_le (by norm_num)))
    (ProtoR42.leftClosed_shift i) (ProtoR42.leftClosed_sub_box i)
    (i.hfm.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)) i.pfm
  obtain ⟨κ, hκ, dec⟩ := DiplomPhysical.Pullback.HalfDecay.physical_profile_decay
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    i.h i.hx i.sAm i.sfm i.hum i.sAp i.sfp i.hup i.ip.1 i.ip.2 i.tr i.ph
  have hH0 : 0 ≤ P.stateHi - P.stateLo := by linarith
  let C : ℝ := max L1 L2 * (P.stateHi - P.stateLo)
  refine ⟨C, by dsimp only [C]; positivity, κ, hκ, fun t ξ hξ => ?_⟩
  have hxmem : (P.x0 t, t) ∈ leftClosed P.x0 := ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩
  have hy1 : φm (P.x0 t) t ∈ Icc P.stateLo P.stateHi := i.h.range_m (P.x0 t, t) hxmem
  have hk := DiplomPhysical.Pullback.A1Loc.k1V0_mem_left (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q t hξ
  have hy2 : φm (P.x0 t) t + Qm ξ t ∈ Icc P.stateLo P.stateHi := ⟨hk.1.le, hk.2.le⟩
  have hQdec : |Qm ξ t| ≤ (P.stateHi - P.stateLo) * Real.exp (-κ * |ξ|) := by
    have h := (dec t (fun z => Qm z t) (fun z => Qp z t) (q.L t) (q.R t)).1 ξ hξ.le
    have hexp : κ * ξ = -κ * |ξ| := by rw [abs_of_neg hξ]; ring
    rwa [hexp] at h
  have hA : |A0L P φm Qm t ξ - P.Am (φm (P.x0 t) t) (P.x0 t) t 0| ≤ L1 * |Qm ξ t| := by
    have h := hAlip.2 (P.x0 t) t hxmem 0 ⟨le_rfl, i.hE.le⟩
      (φm (P.x0 t) t) hy1 (φm (P.x0 t) t + Qm ξ t) hy2
    simpa only [A0L, full, add_sub_cancel_left] using h
  have hf : |P.fm (φm (P.x0 t) t + Qm ξ t) (P.x0 t) t 0 - P.fm (φm (P.x0 t) t) (P.x0 t) t 0|
      ≤ L2 * |Qm ξ t| := by
    have h := hFlip.2 (P.x0 t) t hxmem 0 ⟨le_rfl, i.hE.le⟩
      (φm (P.x0 t) t) hy1 (φm (P.x0 t) t + Qm ξ t) hy2
    simpa only [full, add_sub_cancel_left] using h
  constructor
  · calc |A0L P φm Qm t ξ - P.Am (φm (P.x0 t) t) (P.x0 t) t 0|
        ≤ L1 * |Qm ξ t| := hA
      _ ≤ L1 * ((P.stateHi - P.stateLo) * Real.exp (-κ * |ξ|)) := mul_le_mul_of_nonneg_left hQdec hL1
      _ ≤ C * Real.exp (-κ * |ξ|) := by
          dsimp only [C]
          have h1 : L1 ≤ max L1 L2 := le_max_left _ _
          have he : 0 ≤ Real.exp (-κ * |ξ|) := (Real.exp_pos _).le
          nlinarith [mul_le_mul_of_nonneg_right h1 hH0]
  · calc |P.fm (φm (P.x0 t) t + Qm ξ t) (P.x0 t) t 0 - P.fm (φm (P.x0 t) t) (P.x0 t) t 0|
        ≤ L2 * |Qm ξ t| := hf
      _ ≤ L2 * ((P.stateHi - P.stateLo) * Real.exp (-κ * |ξ|)) := mul_le_mul_of_nonneg_left hQdec hL2
      _ ≤ C * Real.exp (-κ * |ξ|) := by
          dsimp only [C]
          have h2 : L2 ≤ max L1 L2 := le_max_right _ _
          have he : 0 ≤ Real.exp (-κ * |ξ|) := (Real.exp_pos _).le
          nlinarith [mul_le_mul_of_nonneg_right h2 hH0]
theorem slope_m_bound (i : Inputs P φm φp p₀ E) :
    ∃ M ≥ 0, ∀ t : ℝ, |LayerSourceJet.slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t| ≤ M := by
  obtain ⟨M, hM0, hGL⟩ := ProtoR39.GL_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  refine ⟨M, hM0, fun t => ?_⟩
  have h1 : (1 : ℝ) ∈ ParameterDerivativeContract.spatialInterval := by
    simp only [ParameterDerivativeContract.spatialInterval]
    exact ⟨by norm_num, by norm_num⟩
  have h := hGL 1 h1 t
  have hfirst : |-(ProtoR38.FL P φm 1 t / ProtoR38.AL P φm 1 t)| ≤ M :=
    le_trans (le_add_of_nonneg_right (abs_nonneg _)) h
  have hcoord : coordinate (-1) P.x0 1 t = P.x0 t := by
    simp only [coordinate]; ring
  have heq : -(ProtoR38.FL P φm 1 t / ProtoR38.AL P φm 1 t)
      = LayerSourceJet.slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t := by
    simp only [ProtoR38.FL, ProtoR38.AL, RegularData.full, LayerSourceJet.slope, hcoord]
    ring
  rwa [heq] at hfirst
theorem B_group_left (i : Inputs P φm φp p₀ E) (t ξ s : ℝ)
    (hs : 0 < s) (hξ : ξ < 0) (hX : -1 < P.x0 t + s * ξ) :
    let a := P.x0 t
    let X := a + s * ξ
    let p := φm X t
    let e := φm a t
    let qq := Qm ξ t
    let d := LayerSourceJet.slope P.Am P.fm e a t
    let dX := deriv (fun x => φm x t) X
    let A0 := A0L P φm Qm t ξ
    let f0 := P.fm (e + qq) a t 0
    let As := P.Am (Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s) X t s
    let fs := P.fm (Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s) X t s
    let Aphi := P.Am e a t 0
    let fphi := P.fm e a t 0
    let AX0 := P.Am (p + qq) X t 0
    let fX0 := P.fm (p + qq) X t 0
    let App := P.Am p X t 0
    let fpp := P.fm p X t 0
    A0 * d + f0 - As * dX - fs
      = (A0 - Aphi) * (d - dX)
        - ((AX0 - App) - (A0 - Aphi)) * dX
        - ((fX0 - fpp) - (f0 - fphi))
        - (As - AX0) * dX
        - (fs - fX0) := by
  dsimp only
  have hXhi : P.x0 t + s * ξ < P.x0 t := by nlinarith [mul_neg_of_pos_of_neg hs hξ]
  have hAa_ne : P.Am (φm (P.x0 t) t) (P.x0 t) t 0 ≠ 0 :=
    (i.h.sign_m (P.x0 t, t) ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩).ne'
  have hAX_ne : P.Am (φm (P.x0 t + s * ξ) t) (P.x0 t + s * ξ) t 0 ≠ 0 :=
    (i.h.sign_m (P.x0 t + s * ξ, t) ⟨hX.le, hXhi.le⟩).ne'
  have hode_a : P.Am (φm (P.x0 t) t) (P.x0 t) t 0
      * LayerSourceJet.slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t
      + P.fm (φm (P.x0 t) t) (P.x0 t) t 0 = 0 := by
    simp only [LayerSourceJet.slope]
    field_simp [hAa_ne]
    ring
  have hode_X : P.Am (φm (P.x0 t + s * ξ) t) (P.x0 t + s * ξ) t 0
      * deriv (fun x => φm x t) (P.x0 t + s * ξ)
      + P.fm (φm (P.x0 t + s * ξ) t) (P.x0 t + s * ξ) t 0 = 0 := by
    rw [(i.h.ode_m (P.x0 t + s * ξ, t) ⟨hX, hXhi⟩).deriv]
    field_simp [hAX_ne]
    ring
  linear_combination hode_a - hode_X
theorem B_uniform_bound_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : Rev15.StrictSideMargin P φm φp) :
    ∃ C ≥ 0, ∃ ε₀ > 0, ε₀ ≤ E ∧
      ∀ t : ℝ, ∀ ε : ℝ, ∀ ξ : ℝ, ∀ s : ℝ,
        0 < ε → ε ≤ ε₀ → ξ < 0 → -1 < P.x0 t + ε * ξ → 0 < s → s ≤ ε →
        |s * (A0L P φm Qm t ξ
                * LayerSourceJet.slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t
              + P.fm (φm (P.x0 t) t + Qm ξ t) (P.x0 t) t 0
              - P.Am (Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
                  (P.x0 t + s * ξ) t s
                * deriv (fun x => φm x t) (P.x0 t + s * ξ)
              - P.fm (Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
                  (P.x0 t + s * ξ) t s)| ≤ C * s ^ 2 := by
  obtain ⟨Cg, hCg, κ, hκ, hgap⟩ := layer_coeff_gap_left (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q
  obtain ⟨K, hK0, hK⟩ := outer_slope_gap_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  obtain ⟨Bp, hBp0, hBp⟩ := Rev96G2SecondOrder.poly_exp_bound hκ
  obtain ⟨M, hM0, hd_bound⟩ := slope_m_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  obtain ⟨CA, hCA0, εA, hεA, hεAE, hmixA⟩ := mixed_term_left (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm P.Am i.hAm i.pAm
  obtain ⟨Cf, hCf0, εf, hεf, hεfE, hmixf⟩ := mixed_term_left (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm P.fm i.hfm i.pfm
  obtain ⟨CdA, hCdA0, εdA, hεdA, hεdAE, hdelA⟩ := delta_coeff_bound_left (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm P.Am i.hAm i.pAm
  obtain ⟨Cdf, hCdf0, εdf, hεdf, hεdfE, hdelf⟩ := delta_coeff_bound_left (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm P.fm i.hfm i.pfm
  let C : ℝ := Cg * K * Bp + CA * (M + 2 * K) + Cf + CdA * (M + 2 * K) + Cdf
  refine ⟨C, by dsimp only [C]; positivity, min (min εA εf) (min εdA εdf), by positivity, ?_, ?_⟩
  · exact (min_le_left _ _).trans ((min_le_left _ _).trans hεAE)
  · intro t ε ξ s hε hεε hξ hX hs hse
    have hεA' : ε ≤ εA := hεε.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hεf' : ε ≤ εf := hεε.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hεdA' : ε ≤ εdA := hεε.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hεdf' : ε ≤ εdf := hεε.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hsξ_ge : ε * ξ ≤ s * ξ := mul_le_mul_of_nonpos_right hse hξ.le
    have hXlo : -1 < P.x0 t + s * ξ := by linarith
    have hXhi : P.x0 t + s * ξ < P.x0 t := by nlinarith [mul_neg_of_pos_of_neg hs hξ]
    let a : ℝ := P.x0 t
    let X : ℝ := a + s * ξ
    let p : ℝ := φm X t
    let e : ℝ := φm a t
    let qq : ℝ := Qm ξ t
    let d : ℝ := LayerSourceJet.slope P.Am P.fm e a t
    let dX : ℝ := deriv (fun x => φm x t) X
    let A0 : ℝ := A0L P φm Qm t ξ
    let f0 : ℝ := P.fm (e + qq) a t 0
    let As : ℝ := P.Am (Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s) X t s
    let fs : ℝ := P.fm (Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s) X t s
    let Aphi : ℝ := P.Am e a t 0
    let fphi : ℝ := P.fm e a t 0
    let AX0 : ℝ := P.Am (p + qq) X t 0
    let fX0 : ℝ := P.fm (p + qq) X t 0
    let App : ℝ := P.Am p X t 0
    let fpp : ℝ := P.fm p X t 0
    have hBg : A0 * d + f0 - As * dX - fs
        = (A0 - Aphi) * (d - dX)
          - ((AX0 - App) - (A0 - Aphi)) * dX
          - ((fX0 - fpp) - (f0 - fphi))
          - (As - AX0) * dX
          - (fs - fX0) := B_group_left i t ξ s hs hξ hXlo
    have hgap' := hgap t ξ hξ
    have hJ_Aa : |A0 - Aphi| ≤ Cg * Real.exp (-κ * |ξ|) := hgap'.1
    have hJ_fa : |f0 - fphi| ≤ Cg * Real.exp (-κ * |ξ|) := hgap'.2
    have hdX_gap : |d - dX| ≤ K * (s * |ξ|) := by
      simpa only [d, dX, a, X, e] using hK t ε ξ s hε hξ hX hs hse
    have hdX_abs : |dX| ≤ M + 2 * K := by
      have hd : |d| ≤ M := hd_bound t
      have hx0 : P.x0 t < 1 := (i.h.geometry.interface_inside t).2
      have hsξ2 : s * |ξ| ≤ 2 := by
        have hpos : s * |ξ| = P.x0 t - X := by dsimp only [X, a]; rw [abs_of_neg hξ]; ring
        linarith
      calc |dX| = |d - (d - dX)| := by ring_nf
        _ ≤ |d| + |d - dX| := abs_sub d (d - dX)
        _ ≤ M + K * (s * |ξ|) := add_le_add hd hdX_gap
        _ ≤ M + 2 * K := by nlinarith [hK0, mul_le_mul_of_nonneg_left hsξ2 hK0]
    have hxi_exp : |ξ| * Real.exp (-κ * |ξ|) ≤ Bp := by
      have h1 : |ξ| ≤ 1 + |ξ| := by linarith
      exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans (hBp |ξ| (abs_nonneg ξ))
    have hmixA' : |s * ((AX0 - App) - (A0 - Aphi))| ≤ CA * s ^ 2 :=
      hmixA t ε ξ s hε hεA' hξ hX hs hse
    have hmixf' : |s * ((fX0 - fpp) - (f0 - fphi))| ≤ Cf * s ^ 2 :=
      hmixf t ε ξ s hε hεf' hξ hX hs hse
    have hdelA' : |As - AX0| ≤ CdA * s := hdelA t ε ξ s hε hεdA' hξ hX hs hse
    have hdelf' : |fs - fX0| ≤ Cdf * s := hdelf t ε ξ s hε hεdf' hξ hX hs hse
    let T1 : ℝ := s * ((A0 - Aphi) * (d - dX))
    let T2 : ℝ := s * ((AX0 - App) - (A0 - Aphi)) * dX
    let T3 : ℝ := s * ((fX0 - fpp) - (f0 - fphi))
    let T4 : ℝ := s * (As - AX0) * dX
    let T5 : ℝ := s * (fs - fX0)
    have hT1 : |T1| ≤ (Cg * K * Bp) * s ^ 2 := by
      dsimp only [T1]
      rw [abs_mul, abs_mul, abs_of_pos hs]
      calc s * (|A0 - Aphi| * |d - dX|)
          ≤ s * ((Cg * Real.exp (-κ * |ξ|)) * (K * (s * |ξ|))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hJ_Aa hdX_gap (abs_nonneg _) (by positivity)) hs.le
        _ = (Cg * K) * (|ξ| * Real.exp (-κ * |ξ|)) * s ^ 2 := by ring
        _ ≤ (Cg * K * Bp) * s ^ 2 := by
            have h1 : (Cg * K) * (|ξ| * Real.exp (-κ * |ξ|)) ≤ Cg * K * Bp := by
              simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hxi_exp (mul_nonneg hCg hK0)
            exact mul_le_mul_of_nonneg_right h1 (sq_nonneg s)
    have hT2 : |T2| ≤ (CA * (M + 2 * K)) * s ^ 2 := by
      dsimp only [T2]
      rw [abs_mul]
      calc |s * ((AX0 - App) - (A0 - Aphi))| * |dX|
          ≤ (CA * s ^ 2) * (M + 2 * K) :=
            mul_le_mul hmixA' hdX_abs (abs_nonneg _) (by positivity)
        _ = (CA * (M + 2 * K)) * s ^ 2 := by ring
    have hT3 : |T3| ≤ Cf * s ^ 2 := hmixf'
    have hT4 : |T4| ≤ (CdA * (M + 2 * K)) * s ^ 2 := by
      dsimp only [T4]
      rw [abs_mul, abs_mul, abs_of_pos hs]
      calc s * |As - AX0| * |dX|
          ≤ s * (CdA * s) * (M + 2 * K) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdelA' hs.le) hdX_abs (abs_nonneg _) (by positivity)
        _ = (CdA * (M + 2 * K)) * s ^ 2 := by ring
    have hT5 : |T5| ≤ Cdf * s ^ 2 := by
      dsimp only [T5]
      rw [abs_mul, abs_of_pos hs]
      calc s * |fs - fX0| ≤ s * (Cdf * s) := mul_le_mul_of_nonneg_left hdelf' hs.le
        _ = Cdf * s ^ 2 := by ring
    have hsum : s * (A0 * d + f0 - As * dX - fs) = T1 - T2 - T3 - T4 - T5 := by
      rw [hBg]; dsimp only [T1, T2, T3, T4, T5]; ring
    change |s * (A0 * d + f0 - As * dX - fs)| ≤ C * s ^ 2
    rw [hsum]
    simpa only [C] using Rev114Scalar.five_abs_le T1 T2 T3 T4 T5
      (Cg * K * Bp) (CA * (M + 2 * K)) Cf (CdA * (M + 2 * K)) Cdf s hT1 hT2 hT3 hT4 hT5
end DiplomPhysical.Pullback.Rev124LeftBUniform
