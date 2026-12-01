import SingularPerturbation.FirstOrder.R54MovingChain

open Set Filter MeasureTheory
open Diplom
open scoped Topology intervalIntegral ContDiff
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.ThirdCoefficients
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.InterfaceJets
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.HalfLineResponse
open DiplomPhysical.FiniteInterval
open ParameterDerivativeContract
open DiplomPhysical.Pullback.ProtoR4Fix
open DiplomPhysical.Pullback.ProtoR12
open DiplomPhysical.Pullback.ProtoR17e
open DiplomPhysical.Pullback.ProtoR26
open DiplomPhysical.Pullback.ProtoR54
namespace DiplomPhysical.Pullback.ProtoR55
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
set_option maxHeartbeats 16000000 in
theorem movingLayer_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : x ∈ Ioo (-1) (P.x0 t)) :
    HasDerivAt (fun s => leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
        (dMinus P φm φp Qm Qp E) ((x - P.x0 s) / ε) s)
      (deriv (fun t' => leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
          (dMinus P φm φp Qm Qp E) ((x - P.x0 t) / ε) t') t
        + leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E)
            ((x - P.x0 t) / ε) t * (-(deriv P.x0 t) / ε)) t := by

  set ξ₀ : ℝ := (x - P.x0 t) / ε with hξ₀def
  have hξ₀ : ξ₀ < 0 := by
    rw [hξ₀def]
    exact div_neg_of_neg_of_pos (by linarith [hx.2]) hε

  have hYt : HasDerivAt (fun s => leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
      (dMinus P φm φp Qm Qp E) ξ₀ s)
      (deriv (fun t' => leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
        (dMinus P φm φp Qm Qp E) ξ₀ t') t) t := by
    have h := leftY_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
      (Qp := Qp) (E := E) i q hξ₀.le t
    simpa only [← h.deriv] using h

  have hx0d : HasDerivAt P.x0 (deriv P.x0 t) t :=
    ((i.hx.differentiable (by norm_num : (3 : ℕ∞ω) ≠ 0)).differentiableAt).hasDerivAt
  have hinner : HasDerivAt (fun s : ℝ => (x - P.x0 s) / ε) (-(deriv P.x0 t) / ε) t := by
    have h1 : HasDerivAt (fun s : ℝ => x - P.x0 s) (-(deriv P.x0 t)) t := by
      have h := (hasDerivAt_const (x := t) (c := x)).sub hx0d
      convert h using 1
      · ring
    exact h1.div_const ε

  have hloc : ∀ᶠ s in 𝓝 t, (x - P.x0 s) / ε < 0 := by
    have hcont : ContinuousAt (fun s : ℝ => (x - P.x0 s) / ε) t := (hinner.continuousAt)
    exact hcont.preimage_mem_nhds (Iio_mem_nhds hξ₀)

  have hsp : ∀ᶠ s in 𝓝 t, ∀ z ∈ uIcc ξ₀ ((x - P.x0 s) / ε),
      HasDerivAt (fun u => leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
        (dMinus P φm φp Qm Qp E) u s)
        (leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E) z s) z := by
    filter_upwards [hloc] with s hs
    intro z hz
    have hz0 : z < 0 := by
      rcases mem_uIcc.mp hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · linarith
      · linarith
    have hw := ((physical_first_order_of_fixed (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (Qm := Qm) (Qp := Qp) (E := E) i q).minus.spatial s z hz0.le).1
    exact hw.hasDerivAt (Iic_mem_nhds hz0)

  have hVc : ContinuousAt (fun p : ℝ × ℝ => leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
      (dMinus P φm φp Qm Qp E) p.1 p.2) (ξ₀, t) := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ => leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
        (dMinus P φm φp Qm Qp E) p.1 p.2) (Iic 0 ×ˢ univ) :=
      (physical_first_order_of_fixed (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
        (Qm := Qm) (Qp := Qp) (E := E) i q).minus.slope.cont
    have hmem : Iic (0 : ℝ) ×ˢ univ ∈ 𝓝 ((ξ₀, t) : ℝ × ℝ) := by
      rw [nhds_prod_eq]
      exact prod_mem_prod (Iic_mem_nhds hξ₀) univ_mem
    exact hcont.continuousAt hmem

  have hmain := abstract_moving_chain (Y := fun ξ s => leftY (layerA P.Am P.x0 φm Qm)
      (Hm P E φm Qm) (dMinus P φm φp Qm Qp E) ξ s)
    (V := fun ξ s => leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E) ξ s)
    (g := fun s => (x - P.x0 s) / ε) (t₀ := t) (ξ₀ := ξ₀)
    (Dt := deriv (fun t' => leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
      (dMinus P φm φp Qm Qp E) ξ₀ t') t)
    (g' := -(deriv P.x0 t) / ε) hYt hsp hVc hinner hξ₀def.symm
  exact hmain
end DiplomPhysical.Pullback.ProtoR55
