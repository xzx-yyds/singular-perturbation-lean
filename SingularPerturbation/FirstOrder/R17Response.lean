import SingularPerturbation.FirstOrder.R16Response

open Set Filter MeasureTheory
open scoped Topology intervalIntegral
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.ThirdCoefficients
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.InterfaceJets
open DiplomPhysical.Pullback.HalfDecay
open DiplomPhysical.Pullback.HalfLineResponse
open DiplomPhysical.Pullback.TailComparison
open DiplomPhysical.Pullback.LayerForcing
open DiplomPhysical.Pullback.LayerTailSign
open DiplomPhysical.Pullback.JointCThree
open DiplomPhysical.Pullback.FiniteLayerTime
open DiplomPhysical.Pullback.WeightedSource
open DiplomPhysical.Pullback.ProtoR4Proof
open DiplomPhysical.Pullback.ProtoR4Fix
open DiplomPhysical.Pullback.ProtoR5
open DiplomPhysical.Pullback.ProtoR6B
open DiplomPhysical.Pullback.ProtoR6D
open DiplomPhysical.Pullback.ProtoR9
open DiplomPhysical.Pullback.ProtoR9Phys
open DiplomPhysical.Pullback.ProtoR10
open DiplomPhysical.Pullback.ProtoR10Gap
open DiplomPhysical.Pullback.ProtoR11
open DiplomPhysical.Pullback.ProtoR12
open DiplomPhysical.Pullback.ProtoR13
open DiplomPhysical.Pullback.ProtoR15
open DiplomPhysical.Pullback.ProtoR16
namespace DiplomPhysical.Pullback.ProtoR17
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem kernel_le_exp {b : ℝ → ℝ} {A : ℝ} (hc : ContinuousOn b (Ici 0))
    (cap : ∀ z ≥ 0, b z ≤ A) {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) :
    kernel b s r ≤ Real.exp (A * (r - s)) := by
  have hint : IntervalIntegrable b volume s r :=
    (hc.mono (show uIcc s r ⊆ Ici 0 by rw [uIcc_of_le hsr]; exact fun z hz => hs.trans hz.1)).intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on hsr hint (intervalIntegrable_const (c := A))
    (fun z hz => cap z (hs.trans hz.1))
  unfold kernel
  apply Real.exp_le_exp.mpr
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm A] using hmono
theorem rightK_continuousOn (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) {r : ℝ}
    (hr : 0 ≤ r) :
    ContinuousOn (fun p : ℝ × ℝ => rightK P φp Qp p.1 r p.2)
      (Ici 0 ×ˢ univ) := by
  have hbj := (right_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).coeff.cont
  have hA := half_primitive hbj
  have hAr : Continuous (fun t : ℝ => ∫ z in (0:ℝ)..r, layerA P.Ap P.x0 φp Qp z t) :=
    hA.comp_continuous (continuous_const.prodMk continuous_id) (fun t => ⟨hr, trivial⟩)
  have hcont : ContinuousOn
      (fun p : ℝ × ℝ => Real.exp ((∫ z in (0:ℝ)..r, layerA P.Ap P.x0 φp Qp z p.2)
        - (∫ z in (0:ℝ)..p.1, layerA P.Ap P.x0 φp Qp z p.2))) (Ici 0 ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn (((hAr.comp continuous_snd).continuousOn).sub hA)
  refine hcont.congr ?_
  intro p hp
  have hs : 0 ≤ p.1 := hp.1
  have hint1 : IntervalIntegrable (fun z => layerA P.Ap P.x0 φp Qp z p.2) volume 0 r :=
    (hbj.comp ((continuousOn_id (s := uIcc 0 r)).prodMk
      (continuousOn_const (s := uIcc 0 r) (c := p.2)))
      (fun z hz => ⟨by
        have hz' : z ∈ Icc 0 r := by simpa only [uIcc_of_le hr] using hz
        exact hz'.1, trivial⟩)).intervalIntegrable
  have hint2 : IntervalIntegrable (fun z => layerA P.Ap P.x0 φp Qp z p.2) volume 0 p.1 :=
    (hbj.comp ((continuousOn_id (s := uIcc 0 p.1)).prodMk
      (continuousOn_const (s := uIcc 0 p.1) (c := p.2)))
      (fun z hz => ⟨by
        have hz' : z ∈ Icc 0 p.1 := by simpa only [uIcc_of_le hs] using hz
        exact hz'.1, trivial⟩)).intervalIntegrable
  show rightK P φp Qp p.1 r p.2 = Real.exp ((∫ z in (0:ℝ)..r, layerA P.Ap P.x0 φp Qp z p.2)
    - (∫ z in (0:ℝ)..p.1, layerA P.Ap P.x0 φp Qp z p.2))
  unfold rightK kernel
  congr 1
  have h := intervalIntegral.integral_interval_sub_left hint1 hint2
  linarith
end DiplomPhysical.Pullback.ProtoR17
