import SingularPerturbation.FirstOrder.Rev32LayerGap

set_option autoImplicit false
open Set Filter
open scoped Topology intervalIntegral ContDiff
open Diplom
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.ThirdCoefficients
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.InterfaceJets
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.FiniteInterval
open DiplomPhysical.Pullback.FiniteLayerTime
open ParameterDerivativeContract
open DiplomPhysical.Pullback.ProtoR4Fix
open DiplomPhysical.Pullback.ProtoR12
open DiplomPhysical.Pullback.ProtoR26
open DiplomPhysical.Pullback.ProtoR23
namespace DiplomPhysical.Pullback.Rev34
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem Qp_layer_gap (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε ξ t : ℝ} (hε : 0 < ε) (hξ : 0 < ξ) :
    deriv (fun τ => Qp ξ τ) t
        - deriv (fun τ => Qp ((P.x0 t + ε * ξ - P.x0 τ) / ε) τ) t
      = deriv P.x0 t / ε * deriv (fun u => Qp u t) ξ := by
  have seg := physical_segments_c1 (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
    (p₀ := p₀) i.h i.hx i.sAm i.sfm i.hum i.sAp i.sfp i.hup i.ip.1 i.ip.2 i.tr q.L q.R
  set X : ℝ := 2 * ξ with hX
  have hXpos : 0 < X := by rw [hX]; linarith
  have hXne : X ≠ 0 := ne_of_gt hXpos
  have hXge : (0 : ℝ) ≤ X := le_of_lt hXpos
  have hΦ : ContDiffOn ℝ 1 (fun z : ℝ × ℝ => Qp (X * z.1) z.2) strip := seg.2 X hXge
  have hnhds : strip ∈ 𝓝 (((1 / 2 : ℝ), t) : ℝ × ℝ) :=
    prod_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num)) univ_mem
  have hD : HasFDerivAt (fun z : ℝ × ℝ => Qp (X * z.1) z.2)
      (fderivWithin ℝ (fun z : ℝ × ℝ => Qp (X * z.1) z.2) strip ((1 / 2 : ℝ), t))
      ((1 / 2 : ℝ), t) :=
    ((hΦ.differentiableOn one_ne_zero _ (mem_of_mem_nhds hnhds)).hasFDerivWithinAt).hasFDerivAt
      hnhds
  have hx0 : HasDerivAt P.x0 (deriv P.x0 t) t :=
    ((i.hx.differentiable (by norm_num : ((3 : ℕ) : ℕ∞ω) ≠ 0)).differentiableAt).hasDerivAt

  have hbase : ξ / X = 1 / 2 := by
    rw [hX]
    field_simp

  have hfixΦ : HasDerivAt (fun τ => Qp (X * (ξ / X)) τ)
      ((fderivWithin ℝ (fun z : ℝ × ℝ => Qp (X * z.1) z.2) strip ((1 / 2 : ℝ), t)) (0, 1)) t := by
    have hcurve : HasDerivAt (fun τ : ℝ => (ξ / X, τ)) ((0 : ℝ), 1) t :=
      (hasDerivAt_const (x := t) (c := ξ / X)).prodMk (hasDerivAt_id t)
    have := hD.comp_hasDerivAt_of_eq t hcurve (by rw [hbase])
    exact this

  have hsel : HasDerivAt (fun τ => (P.x0 t + ε * ξ - P.x0 τ) / ε / X)
      ((-(deriv P.x0 t) / ε) / X) t := by
    have h1 : HasDerivAt (fun τ : ℝ => P.x0 t + ε * ξ - P.x0 τ) (-(deriv P.x0 t)) t :=
      hx0.const_sub (P.x0 t + ε * ξ)
    exact (h1.div_const ε).div_const X
  have hmovΦ : HasDerivAt (fun τ => Qp (X * ((P.x0 t + ε * ξ - P.x0 τ) / ε / X)) τ)
      ((fderivWithin ℝ (fun z : ℝ × ℝ => Qp (X * z.1) z.2) strip ((1 / 2 : ℝ), t))
        ((-(deriv P.x0 t) / ε) / X, 1)) t := by
    have hcurve : HasDerivAt (fun τ : ℝ => ((P.x0 t + ε * ξ - P.x0 τ) / ε / X, τ))
        ((-(deriv P.x0 t) / ε) / X, 1) t := hsel.prodMk (hasDerivAt_id t)
    have hpt : ((P.x0 t + ε * ξ - P.x0 t) / ε / X) = 1 / 2 := by
      have h1 : (P.x0 t + ε * ξ - P.x0 t) / ε = ξ := by
        rw [add_sub_cancel_left]
        exact mul_div_cancel_left₀ ξ (ne_of_gt hε)
      rw [h1, hbase]
    exact hD.comp_hasDerivAt_of_eq t hcurve (by rw [hpt])

  have hspaceΦ : HasDerivAt (fun u => Qp (X * (u / X)) t)
      ((fderivWithin ℝ (fun z : ℝ × ℝ => Qp (X * z.1) z.2) strip ((1 / 2 : ℝ), t))
        (1 / X, 0)) ξ := by
    have hcurve : HasDerivAt (fun u : ℝ => (u / X, t)) (1 / X, (0 : ℝ)) ξ :=
      (hasDerivAt_id ξ).div_const X |>.prodMk (hasDerivAt_const (x := ξ) (c := t))
    have := hD.comp_hasDerivAt_of_eq ξ hcurve (by rw [hbase])
    exact this

  have hid : ∀ u τ : ℝ, Qp (X * (u / X)) τ = Qp u τ := by
    intro u τ
    rw [mul_div_cancel₀ u hXne]
  have hfix' : HasDerivAt (fun τ => Qp ξ τ)
      ((fderivWithin ℝ (fun z : ℝ × ℝ => Qp (X * z.1) z.2) strip ((1 / 2 : ℝ), t)) (0, 1)) t :=
    hfixΦ.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => (hid ξ τ).symm)
  have hmov' : HasDerivAt (fun τ => Qp ((P.x0 t + ε * ξ - P.x0 τ) / ε) τ)
      ((fderivWithin ℝ (fun z : ℝ × ℝ => Qp (X * z.1) z.2) strip ((1 / 2 : ℝ), t))
        ((-(deriv P.x0 t) / ε) / X, 1)) t :=
    hmovΦ.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ => (hid _ τ).symm)
  have hspace' : HasDerivAt (fun u => Qp u t)
      ((fderivWithin ℝ (fun z : ℝ × ℝ => Qp (X * z.1) z.2) strip ((1 / 2 : ℝ), t))
        (1 / X, 0)) ξ :=
    hspaceΦ.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => (hid u t).symm)

  set D := fderivWithin ℝ (fun z : ℝ × ℝ => Qp (X * z.1) z.2) strip ((1 / 2 : ℝ), t) with hDdef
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
  ring
end DiplomPhysical.Pullback.Rev34
