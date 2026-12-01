import SingularPerturbation.FirstOrder.A1StateWindow
import SingularPerturbation.FirstOrder.A1UxiDiff2
import SingularPerturbation.FirstOrder.A1UxixiPhys
import SingularPerturbation.FirstOrder.R17Left
import SingularPerturbation.FirstOrder.R58Q0Moving
import SingularPerturbation.FirstOrder.R60RegTime
import SingularPerturbation.FirstOrder.Rev119RightResidual

set_option autoImplicit false
set_option maxHeartbeats 16000000
open Set Filter
open scoped Topology intervalIntegral ContDiff
open Diplom
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.ThirdCoefficients
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.JointCThree
open DiplomPhysical.Pullback.InterfaceJets
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.HalfLineResponse
open DiplomPhysical.FiniteInterval
open DiplomPhysical.Pullback.FiniteLayerTime
open ParameterDerivativeContract
open DiplomPhysical.Pullback.ProtoR4Fix
open DiplomPhysical.Pullback.ProtoR7
open DiplomPhysical.Pullback.ProtoR7Phys
open DiplomPhysical.Pullback.ProtoR12
open DiplomPhysical.Pullback.ProtoR17e
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR26
open DiplomPhysical.Pullback.ProtoR36
open DiplomPhysical.Pullback.ProtoR37
open DiplomPhysical.Pullback.ProtoR49
open DiplomPhysical.Pullback.ProtoR55
open DiplomPhysical.Pullback.ProtoR57
open DiplomPhysical.Pullback.ProtoR58
namespace DiplomPhysical.Pullback.Rev120LeftScale
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def VLeft (P : EquationData) (E : ℝ) (φ : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  variation (fun z => alphaL P E φ z p.2) (fun z => betaL P E φ z p.2) 0 p.1
theorem leftClosed_mem_nhds (i : Inputs P φm φp p₀ E) {x t : ℝ}
    (hx : x ∈ Ioo (-1) (P.x0 t)) :
    leftClosed P.x0 ∈ 𝓝 (x, t) := by
  have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t), -1 < p.1 :=
    continuous_fst.continuousAt.eventually (Ioi_mem_nhds hx.1)
  have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t), p.1 < P.x0 p.2 :=
    (isOpen_lt continuous_fst (i.hx.continuous.comp continuous_snd)).mem_nhds hx.2
  filter_upwards [h1, h2] with p hp1 hp2
  exact ⟨hp1.le, hp2.le⟩
theorem outer_path_left (i : Inputs P φm φp p₀ E) {s ξ t : ℝ}
    (hi : P.x0 t + s * ξ ∈ Ioo (-1) (P.x0 t)) :
    HasDerivAt (fun τ => φm (P.x0 τ + s * ξ) τ)
      (fderivWithin ℝ (Function.uncurry φm) (leftClosed P.x0) (P.x0 t + s * ξ, t)
        (deriv P.x0 t, 1)) t := by
  have hC := left_physical_c3 i.h i.hx i.sAm i.sfm i.hum
  have hN := leftClosed_mem_nhds i hi
  have H := ((hC.differentiableOn (by norm_num) _ (mem_of_mem_nhds hN)).hasFDerivWithinAt).hasFDerivAt hN
  have hX := (i.hx.differentiable (by norm_num : (3 : ℕ∞ω) ≠ 0) t).hasDerivAt
  exact H.comp_hasDerivAt_of_eq t ((hX.add_const (s * ξ)).prodMk (hasDerivAt_id t)) rfl
theorem phi_fixed_value_left (i : Inputs P φm φp p₀ E) {x t : ℝ}
    (hx : x ∈ Ioo (-1) (P.x0 t)) :
    HasDerivAt (fun τ => φm x τ)
      ((fderivWithin ℝ (Function.uncurry φm) (leftClosed P.x0) (x, t)) (0, 1)) t := by
  have hC := left_physical_c3 i.h i.hx i.sAm i.sfm i.hum
  have hN := leftClosed_mem_nhds i hx
  have hD := ((hC.differentiableOn (by norm_num) _ (mem_of_mem_nhds hN)).hasFDerivWithinAt).hasFDerivAt hN
  exact hD.comp_hasDerivAt_of_eq t
    ((hasDerivAt_const (x := t) (c := x)).prodMk (hasDerivAt_id t)) rfl
theorem phi_spatial_left (i : Inputs P φm φp p₀ E) {x t : ℝ}
    (hx : x ∈ Ioo (-1) (P.x0 t)) :
    HasDerivAt (fun y => φm y t)
      ((fderivWithin ℝ (Function.uncurry φm) (leftClosed P.x0) (x, t)) (1, 0)) x := by
  have hC := left_physical_c3 i.h i.hx i.sAm i.sfm i.hum
  have hN := leftClosed_mem_nhds i hx
  have hD := ((hC.differentiableOn (by norm_num) _ (mem_of_mem_nhds hN)).hasFDerivWithinAt).hasFDerivAt hN
  exact hD.comp_hasDerivAt_of_eq x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const (x := x) (c := t))) rfl
theorem strip_path_left (i : Inputs P φm φp p₀ E) {s ξ t : ℝ}
    (hs : 0 < s) (hξ : ξ < 0) (hi : P.x0 t + s * ξ ∈ Ioo (-1) (P.x0 t)) :
    HasDerivAt (fun τ => regM P φm E (P.x0 τ + s * ξ) τ)
      (fderivWithin ℝ (VLeft P E φm) strip (1 + s * ξ / (P.x0 t - (-1)), t)
        (-(s * ξ) * deriv P.x0 t / (P.x0 t - (-1)) ^ 2, 1)) t := by
  have hab := left_alpha_beta_c1' (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  have hC : ContDiffOn ℝ 1 (VLeft P E φm) strip := variation_c1 0 hab.1 hab.2
  have hd (τ : ℝ) : 0 < P.x0 τ - (-1) := by
    have := (i.h.geometry.interface_inside τ).1
    linarith
  have hsξ : s * ξ < 0 := mul_neg_of_pos_of_neg hs hξ
  have hh : 0 < 1 + s * ξ / (P.x0 t - (-1)) ∧ 1 + s * ξ / (P.x0 t - (-1)) < 1 := by
    constructor
    · have h1 : -1 < s * ξ / (P.x0 t - (-1)) := by
        rw [lt_div_iff₀ (hd t)]
        linarith [hi.1]
      linarith
    · have h2 : s * ξ / (P.x0 t - (-1)) < 0 := div_neg_of_neg_of_pos hsξ (hd t)
      linarith
  have hN : strip ∈ 𝓝 (1 + s * ξ / (P.x0 t - (-1)), t) :=
    prod_mem_nhds (Icc_mem_nhds hh.1 hh.2) univ_mem
  have H := ((hC.differentiableOn one_ne_zero _ (mem_of_mem_nhds hN)).hasFDerivWithinAt).hasFDerivAt hN
  have hX := (i.hx.differentiable (by norm_num : (3 : ℕ∞ω) ≠ 0) t).hasDerivAt
  have hz : HasDerivAt (fun τ => 1 + s * ξ / (P.x0 τ - (-1)))
      (-(s * ξ) * deriv P.x0 t / (P.x0 t - (-1)) ^ 2) t := by
    convert! (((hasDerivAt_const t (s * ξ)).div (hX.sub_const (-1)) (ne_of_gt (hd t))).const_add 1) using 1
    ring
  have H' := H.comp_hasDerivAt_of_eq (l := VLeft P E φm) t (hz.prodMk (hasDerivAt_id t)) rfl
  refine H'.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)
  change regM P φm E (P.x0 τ + s * ξ) τ = VLeft P E φm (1 + s * ξ / (P.x0 τ - (-1)), τ)
  have harg : ((P.x0 τ + s * ξ - (-1)) / (P.x0 τ - (-1)), τ)
      = (1 + s * ξ / (P.x0 τ - (-1)), τ) := by
    rw [Prod.mk.injEq]
    refine ⟨?_, rfl⟩
    have hne : P.x0 τ - (-1) ≠ 0 := ne_of_gt (hd τ)
    rw [one_add_div hne]
    congr 1
    ring
  rw [regM_eq_regSolM, regSolM_eq_variation]
  exact congrArg (VLeft P E φm) harg
theorem regM_fixed_deriv (i : Inputs P φm φp p₀ E) {x t : ℝ}
    (hx : x ∈ Ioo (-1) (P.x0 t)) (hx0 : HasDerivAt P.x0 (deriv P.x0 t) t)
    (hb : P.x0 t - (-1) ≠ 0) :
    HasDerivAt (fun τ => regM P φm E x τ)
      ((fderivWithin ℝ (VLeft P E φm) strip ((x - (-1)) / (P.x0 t - (-1)), t))
        (-(x - (-1)) * deriv P.x0 t / (P.x0 t - (-1)) ^ 2, 1)) t := by
  have hab := left_alpha_beta_c1' (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  have hV : ContDiffOn ℝ 1 (VLeft P E φm) strip := variation_c1 0 hab.1 hab.2
  have hd : 0 < P.x0 t - (-1) := by
    have := (i.h.geometry.interface_inside t).1
    linarith
  have hz0 : 0 < (x - (-1)) / (P.x0 t - (-1)) := div_pos (by linarith [hx.1]) hd
  have hz1 : (x - (-1)) / (P.x0 t - (-1)) < 1 := by
    rw [div_lt_one hd]; linarith [hx.2]
  have hN : strip ∈ 𝓝 ((x - (-1)) / (P.x0 t - (-1)), t) :=
    prod_mem_nhds (Icc_mem_nhds hz0 hz1) univ_mem
  have hD := ((hV.differentiableOn one_ne_zero _ (mem_of_mem_nhds hN)).hasFDerivWithinAt).hasFDerivAt hN
  have hden : HasDerivAt (fun τ => P.x0 τ - (-1)) (deriv P.x0 t) t := hx0.sub_const (-1)
  have hinv := hden.inv hb
  have hmul : HasDerivAt (fun τ => (x - (-1)) * (P.x0 τ - (-1))⁻¹)
      ((x - (-1)) * (-(deriv P.x0 t) / (P.x0 t - (-1)) ^ 2)) t := hinv.const_mul (x - (-1))
  have hcur_mul : HasDerivAt (fun τ => ((x - (-1)) * (P.x0 τ - (-1))⁻¹, τ))
      ((x - (-1)) * (-(deriv P.x0 t) / (P.x0 t - (-1)) ^ 2), 1) t :=
    hmul.prodMk (hasDerivAt_id t)
  have hcur : HasDerivAt (fun τ => ((x - (-1)) / (P.x0 τ - (-1)), τ))
      (-(x - (-1)) * deriv P.x0 t / (P.x0 t - (-1)) ^ 2, 1) t := by
    have hcongr := hcur_mul.congr_of_eventuallyEq
      (Eventually.of_forall fun τ => by
        show ((x - (-1)) * (P.x0 τ - (-1))⁻¹, τ) = ((x - (-1)) / (P.x0 τ - (-1)), τ)
        rw [div_eq_mul_inv])
    exact hcongr.congr_deriv (by rw [Prod.mk.injEq]; exact ⟨by ring, rfl⟩)
  have hcomp := hD.comp_hasDerivAt_of_eq t hcur rfl
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)
  change regM P φm E x τ = VLeft P E φm ((x - (-1)) / (P.x0 τ - (-1)), τ)
  rw [regM_eq_regSolM, regSolM_eq_variation]
  rfl
theorem regM_spatial_left (i : Inputs P φm φp p₀ E) {x t : ℝ}
    (hx : x ∈ Ioo (-1) (P.x0 t)) :
    HasDerivAt (fun y => regM P φm E y t)
      ((fderivWithin ℝ (VLeft P E φm) strip ((x - (-1)) / (P.x0 t - (-1)), t)) (1, 0)
        / (P.x0 t - (-1))) x := by
  have hab := left_alpha_beta_c1' (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  have hV : ContDiffOn ℝ 1 (VLeft P E φm) strip := variation_c1 0 hab.1 hab.2
  have hd : 0 < P.x0 t - (-1) := by
    have := (i.h.geometry.interface_inside t).1
    linarith
  have hz0 : 0 < (x - (-1)) / (P.x0 t - (-1)) := div_pos (by linarith [hx.1]) hd
  have hz1 : (x - (-1)) / (P.x0 t - (-1)) < 1 := by
    rw [div_lt_one hd]; linarith [hx.2]
  have hN : strip ∈ 𝓝 ((x - (-1)) / (P.x0 t - (-1)), t) :=
    prod_mem_nhds (Icc_mem_nhds hz0 hz1) univ_mem
  have hD := ((hV.differentiableOn one_ne_zero _ (mem_of_mem_nhds hN)).hasFDerivWithinAt).hasFDerivAt hN
  have hcurve : HasDerivAt (fun y : ℝ => ((y - (-1)) / (P.x0 t - (-1)), t))
      (1 / (P.x0 t - (-1)), (0 : ℝ)) x :=
    (((hasDerivAt_id x).sub_const (-1)).div_const (P.x0 t - (-1))).prodMk
      (hasDerivAt_const (x := x) (c := t))
  have hcomp := hD.comp_hasDerivAt_of_eq x hcurve rfl
  have hcongr := hcomp.congr_of_eventuallyEq (Eventually.of_forall fun y => by
    change regM P φm E y t = VLeft P E φm ((y - (-1)) / (P.x0 t - (-1)), t)
    rw [regM_eq_regSolM, regSolM_eq_variation]
    rfl)
  refine hcongr.congr_deriv ?_
  have hsm : ((1 / (P.x0 t - (-1))), (0 : ℝ)) = (1 / (P.x0 t - (-1))) • ((1 : ℝ), (0 : ℝ)) := by
    ext <;> simp
  rw [hsm, map_smul]
  ring
theorem Qm_layer_gap (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε ξ t : ℝ} (hε : 0 < ε) (hξ : ξ < 0) :
    deriv (fun τ => Qm ξ τ) t
        - deriv (fun τ => Qm ((P.x0 t + ε * ξ - P.x0 τ) / ε) τ) t
      = deriv P.x0 t / ε * deriv (fun u => Qm u t) ξ := by
  have seg := physical_segments_c1 (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
    (p₀ := p₀) i.h i.hx i.sAm i.sfm i.hum i.sAp i.sfp i.hup i.ip.1 i.ip.2 i.tr q.L q.R
  set X : ℝ := 2 * ξ with hX
  have hXneg : X < 0 := by rw [hX]; linarith
  have hXne : X ≠ 0 := ne_of_lt hXneg
  have hXle : X ≤ 0 := le_of_lt hXneg
  have hΦ : ContDiffOn ℝ 1 (fun z : ℝ × ℝ => Qm (X * z.1) z.2) strip := seg.1 X hXle
  have hnhds : strip ∈ 𝓝 (((1 / 2 : ℝ), t) : ℝ × ℝ) :=
    prod_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num)) univ_mem
  have hD : HasFDerivAt (fun z : ℝ × ℝ => Qm (X * z.1) z.2)
      (fderivWithin ℝ (fun z : ℝ × ℝ => Qm (X * z.1) z.2) strip ((1 / 2 : ℝ), t))
      ((1 / 2 : ℝ), t) :=
    ((hΦ.differentiableOn one_ne_zero _ (mem_of_mem_nhds hnhds)).hasFDerivWithinAt).hasFDerivAt hnhds
  have hx0 : HasDerivAt P.x0 (deriv P.x0 t) t :=
    ((i.hx.differentiable (by norm_num : ((3 : ℕ) : ℕ∞ω) ≠ 0)).differentiableAt).hasDerivAt
  have hbase : ξ / X = 1 / 2 := by
    rw [hX]
    field_simp
    exact div_self hξ.ne
  have hfixΦ : HasDerivAt (fun τ => Qm (X * (ξ / X)) τ)
      ((fderivWithin ℝ (fun z : ℝ × ℝ => Qm (X * z.1) z.2) strip ((1 / 2 : ℝ), t)) (0, 1)) t := by
    have hcurve : HasDerivAt (fun τ : ℝ => (ξ / X, τ)) ((0 : ℝ), 1) t :=
      (hasDerivAt_const (x := t) (c := ξ / X)).prodMk (hasDerivAt_id t)
    exact hD.comp_hasDerivAt_of_eq t hcurve (by rw [hbase])
  have hsel : HasDerivAt (fun τ => (P.x0 t + ε * ξ - P.x0 τ) / ε / X)
      ((-(deriv P.x0 t) / ε) / X) t := by
    have h1 : HasDerivAt (fun τ : ℝ => P.x0 t + ε * ξ - P.x0 τ) (-(deriv P.x0 t)) t :=
      hx0.const_sub (P.x0 t + ε * ξ)
    exact (h1.div_const ε).div_const X
  have hmovΦ : HasDerivAt (fun τ => Qm (X * ((P.x0 t + ε * ξ - P.x0 τ) / ε / X)) τ)
      ((fderivWithin ℝ (fun z : ℝ × ℝ => Qm (X * z.1) z.2) strip ((1 / 2 : ℝ), t))
        ((-(deriv P.x0 t) / ε) / X, 1)) t := by
    have hcurve : HasDerivAt (fun τ : ℝ => ((P.x0 t + ε * ξ - P.x0 τ) / ε / X, τ))
        ((-(deriv P.x0 t) / ε) / X, 1) t := hsel.prodMk (hasDerivAt_id t)
    have hpt : ((P.x0 t + ε * ξ - P.x0 t) / ε / X) = 1 / 2 := by
      have h1 : (P.x0 t + ε * ξ - P.x0 t) / ε = ξ := by
        rw [add_sub_cancel_left]
        exact mul_div_cancel_left₀ ξ (ne_of_gt hε)
      rw [h1, hbase]
    exact hD.comp_hasDerivAt_of_eq t hcurve (by rw [hpt])
  have hspaceΦ : HasDerivAt (fun u => Qm (X * (u / X)) t)
      ((fderivWithin ℝ (fun z : ℝ × ℝ => Qm (X * z.1) z.2) strip ((1 / 2 : ℝ), t))
        (1 / X, 0)) ξ := by
    have hcurve : HasDerivAt (fun u : ℝ => (u / X, t)) (1 / X, (0 : ℝ)) ξ :=
      (hasDerivAt_id ξ).div_const X |>.prodMk (hasDerivAt_const (x := ξ) (c := t))
    exact hD.comp_hasDerivAt_of_eq ξ hcurve (by rw [hbase])
  have hid : ∀ u τ : ℝ, Qm (X * (u / X)) τ = Qm u τ := fun u _ => by rw [mul_div_cancel₀ u hXne]
  have hfix' := hfixΦ.congr_of_eventuallyEq (Eventually.of_forall fun τ => (hid ξ τ).symm)
  have hmov' := hmovΦ.congr_of_eventuallyEq (Eventually.of_forall fun τ => (hid _ τ).symm)
  have hspace' := hspaceΦ.congr_of_eventuallyEq (Eventually.of_forall fun u => (hid u t).symm)
  set D := fderivWithin ℝ (fun z : ℝ × ℝ => Qm (X * z.1) z.2) strip ((1 / 2 : ℝ), t)
  have hlin : D (0, 1) - D ((-(deriv P.x0 t) / ε) / X, 1)
      = ((deriv P.x0 t / ε) / X) * D (1, 0) := by
    rw [DiplomPhysical.Pullback.Rev27.clm_pair_same_time]
    congr 1
    ring
  have hsplit : D (1 / X, 0) = (1 / X) * D (1, 0) := by
    have h : (1 / X, (0 : ℝ)) = (1 / X) • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
    rw [h, map_smul]
    simp
  rw [hfix'.deriv, hmov'.deriv, hspace'.deriv, hlin, hsplit]
  field_simp [hXne]
theorem moving_side_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε ξ t : ℝ} (hε : 0 < ε) (hξ : ξ < 0)
    (hx : P.x0 t + ε * ξ ∈ Ioo (-1) (P.x0 t)) :
    HasDerivAt
      (fun τ => φm (P.x0 τ + ε * ξ) τ + Qm ξ τ
        + ε * (regM P φm E (P.x0 τ + ε * ξ) τ
            + leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E) ξ τ))
      ((fderivWithin ℝ (Function.uncurry φm) (leftClosed P.x0) (P.x0 t + ε * ξ, t))
          (deriv P.x0 t, 1)
        + deriv (fun s => Qm ξ s) t
        + ε * ((fderivWithin ℝ (VLeft P E φm) strip
                (1 + ε * ξ / (P.x0 t - (-1)), t))
              (-(ε * ξ) * deriv P.x0 t / (P.x0 t - (-1)) ^ 2, 1)
            + deriv (fun t' => leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
                (dMinus P φm φp Qm Qp E) ξ t') t)) t := by
  have hp := outer_path_left i (s := ε) (ξ := ξ) (t := t) hx
  have hq := Q0_fixed_time_left i q (ξ := ξ) hξ.le t
  have hr := strip_path_left i hε hξ hx
  have hyEx := leftY_hasDerivAt i q hξ.le t
  have hy := hyEx.differentiableAt.hasDerivAt
  exact (hp.add hq).add ((hr.add hy).const_mul ε)
theorem Un2_four_term_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε x t : ℝ} (hε : 0 < ε) (hx : x ∈ Ioo (-1) (P.x0 t)) :
    HasDerivAt (fun y => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
        (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε y t)
      ((fderivWithin ℝ (Function.uncurry φm) (leftClosed P.x0) (x, t)) (1, 0)
        + (1 / ε) * deriv (fun u => Qm u t) ((x - P.x0 t) / ε)
        + ε * ((fderivWithin ℝ (VLeft P E φm) strip
                ((x - (-1)) / (P.x0 t - (-1)), t)) (1, 0) / (P.x0 t - (-1))
            + leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E)
                ((x - P.x0 t) / ε) t * (1 / ε))) x := by
  exact Un2_x_of_parts_left i q hε hx
    (phi_spatial_left i hx)
    (Un2_x_part_Q0_left i q hε hx)
    (regM_spatial_left i hx)
    (Y_compose_left i q hε hx.2)
theorem Un2_time_fixed_x_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε ξ t : ℝ} (hε : 0 < ε) (_hξ : ξ < 0)
    (hx : P.x0 t + ε * ξ ∈ Ioo (-1) (P.x0 t))
    (hx0 : HasDerivAt P.x0 (deriv P.x0 t) t) (hb : P.x0 t - (-1) ≠ 0) :
    HasDerivAt
      (fun τ => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
        (QlayP P φm φp Qm Qp E) 1 P.x0 ε (P.x0 t + ε * ξ) τ)
      ((fderivWithin ℝ (Function.uncurry φm) (leftClosed P.x0) (P.x0 t + ε * ξ, t)) (0, 1)
        + deriv (fun s => Qm ((P.x0 t + ε * ξ - P.x0 s) / ε) s) t
        + ε * ((fderivWithin ℝ (VLeft P E φm) strip
                ((P.x0 t + ε * ξ - (-1)) / (P.x0 t - (-1)), t))
              (-(P.x0 t + ε * ξ - (-1)) * deriv P.x0 t / (P.x0 t - (-1)) ^ 2, 1)
            + (deriv (fun t' => leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
                  (dMinus P φm φp Qm Qp E) ((P.x0 t + ε * ξ - P.x0 t) / ε) t') t
                + leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E)
                    ((P.x0 t + ε * ξ - P.x0 t) / ε) t * (-(deriv P.x0 t) / ε)))) t := by
  have hnb : ∀ᶠ τ in 𝓝 t, P.x0 t + ε * ξ < P.x0 τ :=
    i.h.geometry.interface_continuous.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hx.2)
  have hφ := phi_fixed_value_left i hx
  have hQ := movingQ0_left i q hε hx
  have hr := regM_fixed_deriv i hx hx0 hb
  have hY := movingLayer_left i q hε hx
  have hcomb := (hφ.add hQ).add ((hr.add hY).const_mul ε)
  have hG : (fun τ => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
        (QlayP P φm φp Qm Qp E) 1 P.x0 ε (P.x0 t + ε * ξ) τ)
      =ᶠ[𝓝 t]
      (fun τ => φm (P.x0 t + ε * ξ) τ + Qm ((P.x0 t + ε * ξ - P.x0 τ) / ε) τ
        + ε * (regM P φm E (P.x0 t + ε * ξ) τ
            + leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E)
                ((P.x0 t + ε * ξ - P.x0 τ) / ε) τ)) := by
    filter_upwards [hnb] with τ hτ
    exact Un2_eq_branch_left (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (E := E) hε hτ
  exact hcomb.congr_of_eventuallyEq hG
theorem Ut2_sub_Ut_eq_Ux_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε ξ t : ℝ} (hε : 0 < ε) (hξ : ξ < 0)
    (hx : P.x0 t + ε * ξ ∈ Ioo (-1) (P.x0 t)) :
    deriv (fun τ => Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ τ ε) t
        - deriv (fun τ => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε (P.x0 t + ε * ξ) τ) t
      = deriv P.x0 t
        * Diplom.Ux (fun x t e => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
            (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 e x t) ε
            (P.x0 t + ε * ξ) t := by
  have hx0 : HasDerivAt P.x0 (deriv P.x0 t) t :=
    ((i.hx.differentiable (by norm_num : (3 : ℕ∞ω) ≠ 0)).differentiableAt).hasDerivAt
  have hb : P.x0 t - (-1) ≠ 0 := by
    have := (i.h.geometry.interface_inside t).1
    linarith
  have hξeq : (P.x0 t + ε * ξ - P.x0 t) / ε = ξ := by
    rw [add_sub_cancel_left]
    exact mul_div_cancel_left₀ ξ (ne_of_gt hε)
  have hM := moving_side_left i q hε hξ hx
  have hMex : (fun τ => φm (P.x0 τ + ε * ξ) τ + Qm ξ τ
      + ε * (regM P φm E (P.x0 τ + ε * ξ) τ
          + leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E) ξ τ))
      = (fun τ => Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ τ ε) := by
    funext τ
    rw [DiplomPhysical.Pullback.A1P1.UintFun_one_expand]
    simp only [ubarM, QlayM]
  have hUt2 : deriv (fun τ => Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ τ ε) t
      = (fderivWithin ℝ (Function.uncurry φm) (leftClosed P.x0) (P.x0 t + ε * ξ, t))
          (deriv P.x0 t, 1)
        + deriv (fun s => Qm ξ s) t
        + ε * ((fderivWithin ℝ (VLeft P E φm) strip (1 + ε * ξ / (P.x0 t - (-1)), t))
              (-(ε * ξ) * deriv P.x0 t / (P.x0 t - (-1)) ^ 2, 1)
            + deriv (fun t' => leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
                (dMinus P φm φp Qm Qp E) ξ t') t) := by
    rw [← hMex]
    exact hM.deriv
  have hF := Un2_time_fixed_x_left i q hε hξ hx hx0 hb
  have hUx := (Un2_four_term_left i q hε hx).deriv
  rw [hUt2, hF.deriv, Diplom.Ux, hUx]
  simp only [hξeq]
  have hQm := Qm_layer_gap i q (t := t) hε hξ
  have hQm' : deriv (fun τ => Qm ((P.x0 t + ε * ξ - P.x0 τ) / ε) τ) t
      = deriv (fun τ => Qm ξ τ) t - (deriv P.x0 t / ε) * deriv (fun u => Qm u t) ξ := by
    linarith [hQm]
  rw [hQm']
  have hφ := DiplomPhysical.Pullback.Rev25.clm_pair
    (fderivWithin ℝ (Function.uncurry φm) (leftClosed P.x0) (P.x0 t + ε * ξ, t)) (deriv P.x0 t)
  have hφ' : (fderivWithin ℝ (Function.uncurry φm) (leftClosed P.x0) (P.x0 t + ε * ξ, t)) (0, 1)
      = (fderivWithin ℝ (Function.uncurry φm) (leftClosed P.x0) (P.x0 t + ε * ξ, t))
          (deriv P.x0 t, 1)
        - deriv P.x0 t
          * (fderivWithin ℝ (Function.uncurry φm) (leftClosed P.x0) (P.x0 t + ε * ξ, t)) (1, 0) := by
    linarith [hφ]
  rw [hφ']
  have hz : (P.x0 t + ε * ξ - (-1)) / (P.x0 t - (-1)) = 1 + ε * ξ / (P.x0 t - (-1)) := by
    field_simp [hb]
    ring
  simp only [hz]
  have hreg := DiplomPhysical.Pullback.Rev27.clm_pair_same_time
    (fderivWithin ℝ (VLeft P E φm) strip (1 + ε * ξ / (P.x0 t - (-1)), t))
    (-(ε * ξ) * deriv P.x0 t / (P.x0 t - (-1)) ^ 2)
    (-(P.x0 t + ε * ξ - (-1)) * deriv P.x0 t / (P.x0 t - (-1)) ^ 2)
  have hreg' :
      (fderivWithin ℝ (VLeft P E φm) strip (1 + ε * ξ / (P.x0 t - (-1)), t))
        (-(P.x0 t + ε * ξ - (-1)) * deriv P.x0 t / (P.x0 t - (-1)) ^ 2, 1)
      = (fderivWithin ℝ (VLeft P E φm) strip (1 + ε * ξ / (P.x0 t - (-1)), t))
          (-(ε * ξ) * deriv P.x0 t / (P.x0 t - (-1)) ^ 2, 1)
        - ((-(ε * ξ) * deriv P.x0 t / (P.x0 t - (-1)) ^ 2)
            - (-(P.x0 t + ε * ξ - (-1)) * deriv P.x0 t / (P.x0 t - (-1)) ^ 2))
          * (fderivWithin ℝ (VLeft P E φm) strip (1 + ε * ξ / (P.x0 t - (-1)), t)) (1, 0) := by
    linarith [hreg]
  rw [hreg']
  have hb2 : P.x0 t + ε * ξ - (-1) = (P.x0 t - (-1)) + ε * ξ := by ring
  rw [hb2, DiplomPhysical.Pullback.Rev26.chi_velocity_gap hb]
  field_simp [ne_of_gt hε, hb]
  ring
theorem G2_eq_eps_ResidualSide_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε ξ t : ℝ} (hε : 0 < ε) (hξ : ξ < 0)
    (hx : P.x0 t + ε * ξ ∈ Ioo (-1) (P.x0 t)) :
    Diplom.G2 P.Am P.fm (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t ε
      = ε * Diplom.ResidualSide P.Am P.fm
          (fun x t e => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 e x t)
          ε (P.x0 t + ε * ξ) t := by
  have hUval := DiplomPhysical.Pullback.A1UxiPhys.UintFun_eq_Un2_comp
    (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (E := E) hε hξ (t := t)
  have hxi := DiplomPhysical.Pullback.A1UxiPhys.Uxi_eq_smul_deriv_Un2
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q t hε hξ hx
  have hxixi := DiplomPhysical.Pullback.A1UxixiPhys.Uxixi_eq_smul_sq_deriv2_Un2
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q t hε hξ hx
  have ht2sub := Ut2_sub_Ut_eq_Ux_left i q hε hξ hx
  have ht2 : Diplom.Ut2 (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t ε
      = Diplom.Ut (fun x t e => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
          (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 e x t) ε (P.x0 t + ε * ξ) t
        + deriv P.x0 t
          * Diplom.Ux (fun x t e => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
              (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 e x t) ε
              (P.x0 t + ε * ξ) t := by
    unfold Diplom.Ut2 Diplom.Ut
    linarith [ht2sub]
  exact DiplomPhysical.Pullback.Rev18.G2_eq_eps_ResidualSide
    P.Am P.fm (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t ε
    (fun x t e => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
      (QlayP P φm φp Qm Qp E) 1 P.x0 e x t)
    hxi hxixi ht2 rfl rfl rfl hUval.symm
theorem UxiLeftExpand_true (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (t ξ s : ℝ) (hs : 0 < s) (hξ : ξ < 0) (hX : P.x0 t + s * ξ ∈ Ioo (-1) (P.x0 t)) :
    Diplom.Uxi (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s
      = deriv (fun z => Qm z t) ξ
        + s * (deriv (fun x => φm x t) (P.x0 t + s * ξ)
            + deriv (fun z => QlayM P φm φp Qm Qp E 1 z t) ξ)
        + s ^ 2 * deriv (fun x => regM P φm E x t) (P.x0 t + s * ξ) := by
  have hdq := DiplomPhysical.Pullback.A1UxiDiff2.Uxi_diff_quot_eq
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q t hs hξ hX
  have hzero := DiplomPhysical.Pullback.A1UxiZero.Uxi_zero
    (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (E := E) t ξ
  have hφ : deriv (fun x => φm x t) (P.x0 t + s * ξ)
      = -P.fm (φm (P.x0 t + s * ξ) t) (P.x0 t + s * ξ) t 0
          / P.Am (φm (P.x0 t + s * ξ) t) (P.x0 t + s * ξ) t 0 :=
    (i.h.ode_m (P.x0 t + s * ξ, t) hX).deriv
  have hreg : deriv (fun x => regM P φm E x t) (P.x0 t + s * ξ)
      = (RegularData.source P.Am P.fm (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0))
            (leftClosed P.x0) (Function.uncurry φm) (P.x0 t + s * ξ, t)
          - RegularData.weightW P.Am P.fm (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0))
              (leftClosed P.x0) (Function.uncurry φm) (P.x0 t + s * ξ, t)
              * regM P φm E (P.x0 t + s * ξ) t)
          / RegularData.weightA P.Am (Function.uncurry φm) (P.x0 t + s * ξ, t) :=
    (Un2_x_part_reg_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i hX).deriv
  have hQ1 : deriv (fun z => QlayM P φm φp Qm Qp E 1 z t) ξ
      = leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E) ξ t := by
    have hsp := ((physical_first_order_of_fixed (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (Qm := Qm) (Qp := Qp) (E := E) i q).minus.spatial t ξ hξ.le).1
    have hdw := hsp.derivWithin ((uniqueDiffWithinAt_Iic ξ).mono (fun y hy => le_trans hy hξ.le))
    have hnh : Iic (0 : ℝ) ∈ 𝓝 ξ := Iic_mem_nhds hξ
    rw [← derivWithin_of_mem_nhds hnh]
    change derivWithin (fun z => leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
        (fun t => physicalLevel P E φm φp Qm Qp t - Vm P E φm t) z t) (Iic 0) ξ
      = leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
        (fun t => physicalLevel P E φm φp Qm Qp t - Vm P E φm t) ξ t
    exact hdw
  rw [hzero] at hdq
  rw [← hφ, ← hreg, ← hQ1] at hdq
  field_simp [hs.ne'] at hdq
  ring_nf at hdq ⊢
  linarith [hdq]
noncomputable def BL (P : EquationData) (φm : ℝ → ℝ → ℝ) (E : ℝ) (t y : ℝ) : ℝ :=
  (RegularData.source P.Am P.fm (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0))
      (leftClosed P.x0) (Function.uncurry φm) (y, t)
    - RegularData.weightW P.Am P.fm (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0))
        (leftClosed P.x0) (Function.uncurry φm) (y, t) * regM P φm E y t)
  / RegularData.weightA P.Am (Function.uncurry φm) (y, t)
noncomputable def hphysL (P : EquationData) (φm : ℝ → ℝ → ℝ) (y t : ℝ) : ℝ :=
  -P.fm (φm y t) y t 0 / P.Am (φm y t) y t 0
theorem UxixiLeftExpand_true (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (t ξ s : ℝ) (hs : 0 < s) (hξ : ξ < 0) (hX : P.x0 t + s * ξ ∈ Ioo (-1) (P.x0 t)) :
    Diplom.Uxixi (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s
      = deriv (fun z => deriv (fun w => Qm w t) z) ξ
        + s * deriv (fun z => deriv (fun w => QlayM P φm φp Qm Qp E 1 w t) z) ξ
        + s ^ 2 * deriv (fun x => deriv (fun y => φm y t) x) (P.x0 t + s * ξ)
        + s ^ 3 * deriv (fun x => deriv (fun y => regM P φm E y t) x) (P.x0 t + s * ξ) := by
  have hev : ∀ᶠ ξ' in 𝓝 ξ, ξ' < 0 ∧ P.x0 t + s * ξ' ∈ Ioo (-1) (P.x0 t) :=
    DiplomPhysical.Pullback.A1UxixiLimit.eventually_strict_side P t hξ hX
  have heq : (fun ξ' => Diplom.Uxi (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ' t s)
      =ᶠ[𝓝 ξ] (fun ξ' => deriv (fun z => Qm z t) ξ'
        + s * (deriv (fun x => φm x t) (P.x0 t + s * ξ')
            + deriv (fun z => QlayM P φm φp Qm Qp E 1 z t) ξ')
        + s ^ 2 * deriv (fun x => regM P φm E x t) (P.x0 t + s * ξ')) := by
    filter_upwards [hev] with ξ' hξ'
    exact UxiLeftExpand_true i q t ξ' s hs hξ'.1 hξ'.2
  rw [show Diplom.Uxixi (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s
      = deriv (fun ξ' => Diplom.Uxi (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ' t s) ξ from rfl]
  rw [heq.deriv_eq]
  have hq2 : HasDerivAt (fun ξ' => deriv (fun z => Qm z t) ξ')
      (deriv (fun z => deriv (fun w => Qm w t) z) ξ) ξ :=
    (DiplomPhysical.Pullback.A1UxixiLimit.Qm_second_hasDerivAt i q t hξ).differentiableAt.hasDerivAt
  have hφ : HasDerivAt (fun ξ' => deriv (fun x => φm x t) (P.x0 t + s * ξ'))
      (s * deriv (fun x => deriv (fun y => φm y t) x) (P.x0 t + s * ξ)) ξ := by
    have heqφ : (fun y => deriv (fun x => φm x t) y) =ᶠ[𝓝 (P.x0 t + s * ξ)]
        (fun y => hphysL P φm y t) := by
      filter_upwards [Ioo_mem_nhds hX.1 hX.2] with y hy
      exact (i.h.ode_m (y, t) hy).deriv
    have hh : HasDerivAt (fun y => hphysL P φm y t)
        (deriv (fun y => hphysL P φm y t) (P.x0 t + s * ξ)) (P.x0 t + s * ξ) := by
      have h := DiplomPhysical.Pullback.A1UxixiLimit.physRatio_hasDerivAt i t hX
      simpa only [hphysL] using h.congr_deriv h.deriv.symm
    have hout := (hh.congr_of_eventuallyEq heqφ).differentiableAt.hasDerivAt
    simpa only [Function.comp_def, mul_comm] using
      hout.comp ξ (DiplomPhysical.Pullback.A1UxixiLimit.path_hasDerivAt P t s ξ)
  have hQ1 : HasDerivAt (fun ξ' => deriv (fun z => QlayM P φm φp Qm Qp E 1 z t) ξ')
      (deriv (fun z => deriv (fun w => QlayM P φm φp Qm Qp E 1 w t) z) ξ) ξ := by
    let Ym : ℝ → ℝ := fun z => QlayM P φm φp Qm Qp E 1 z t
    let Vm' : ℝ → ℝ := fun z => leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
      (dMinus P φm φp Qm Qp E) z t
    have hYV : ∀ z : ℝ, z < 0 → deriv Ym z = Vm' z := by
      intro z hz
      have hsp := ((physical_first_order_of_fixed i q).minus.spatial t z hz.le).1
      have hdw := hsp.derivWithin ((uniqueDiffWithinAt_Iic z).mono (fun y hy => le_trans hy hz.le))
      have hnh : Iic (0 : ℝ) ∈ 𝓝 z := Iic_mem_nhds hz
      have hfun : Ym = fun w => leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
          (dMinus P φm φp Qm Qp E) w t := by
        funext w; rfl
      rw [hfun, ← derivWithin_of_mem_nhds hnh]
      exact hdw
    have hVderiv : HasDerivAt Vm' (layerAx P.Am (Icc P.stateLo P.stateHi) P.x0 φm Qm ξ t * Ym ξ
        + layerA P.Am P.x0 φm Qm ξ t * Vm' ξ + Hm P E φm Qm ξ t) ξ := by
      have hsp := ((physical_first_order_of_fixed i q).minus.spatial t ξ hξ.le).2
      have hdw := hsp.hasDerivAt (Iic_mem_nhds hξ)
      change HasDerivAt (fun w => leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
          (fun t => physicalLevel P E φm φp Qm Qp t - Vm P E φm t) w t)
        (layerAx P.Am (Icc P.stateLo P.stateHi) P.x0 φm Qm ξ t
          * leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
              (fun t => physicalLevel P E φm φp Qm Qp t - Vm P E φm t) ξ t
          + layerA P.Am P.x0 φm Qm ξ t
          * leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
              (fun t => physicalLevel P E φm φp Qm Qp t - Vm P E φm t) ξ t
          + Hm P E φm Qm ξ t) ξ
      exact hdw
    have hYeq : (fun z => deriv Ym z) =ᶠ[𝓝 ξ] Vm' := by
      filter_upwards [Iio_mem_nhds hξ] with z hz
      exact hYV z hz
    exact (hVderiv.congr_of_eventuallyEq hYeq).differentiableAt.hasDerivAt
  have hreg : HasDerivAt (fun ξ' => deriv (fun x => regM P φm E x t) (P.x0 t + s * ξ'))
      (s * deriv (fun x => deriv (fun y => regM P φm E y t) x) (P.x0 t + s * ξ)) ξ := by
    have heqB : (fun y => deriv (fun z => regM P φm E z t) y) =ᶠ[𝓝 (P.x0 t + s * ξ)]
        (fun y => BL P φm E t y) := by
      filter_upwards [Ioo_mem_nhds hX.1 hX.2] with y hy
      exact (Un2_x_part_reg_left i hy).deriv
    have hB : HasDerivAt (fun y => BL P φm E t y)
        (deriv (fun y => BL P φm E t y) (P.x0 t + s * ξ)) (P.x0 t + s * ξ) := by
      have h := DiplomPhysical.Pullback.A1UxixiLimit.physRegRatio_hasDerivAt i t hX
      exact h.congr_deriv h.deriv.symm
    have hout := (hB.congr_of_eventuallyEq heqB).differentiableAt.hasDerivAt
    simpa only [Function.comp_def, mul_comm] using
      hout.comp ξ (DiplomPhysical.Pullback.A1UxixiLimit.path_hasDerivAt P t s ξ)
  have hR : HasDerivAt (fun ξ' => deriv (fun z => Qm z t) ξ'
        + s * (deriv (fun x => φm x t) (P.x0 t + s * ξ')
            + deriv (fun z => QlayM P φm φp Qm Qp E 1 z t) ξ')
        + s ^ 2 * deriv (fun x => regM P φm E x t) (P.x0 t + s * ξ'))
      (deriv (fun z => deriv (fun w => Qm w t) z) ξ
        + s * (s * deriv (fun x => deriv (fun y => φm y t) x) (P.x0 t + s * ξ)
            + deriv (fun z => deriv (fun w => QlayM P φm φp Qm Qp E 1 w t) z) ξ)
        + s ^ 2 * (s * deriv (fun x => deriv (fun y => regM P φm E y t) x) (P.x0 t + s * ξ))) ξ :=
    (hq2.add ((hφ.add hQ1).const_mul s)).add (hreg.const_mul (s ^ 2))
  rw [hR.deriv]
  ring
end DiplomPhysical.Pullback.Rev120LeftScale
