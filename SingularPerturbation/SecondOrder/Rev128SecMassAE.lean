import SingularPerturbation.SecondOrder.Rev128SecCoeffC3
import SingularPerturbation.SecondOrder.Rev128SecU1C2

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.FirstMatch
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {Qm Qp : Field}
noncomputable def QcandField (P : EquationData) (φm φp : Field) (p₀ : ℝ → ℝ)
    (side : Side) : Field :=
  fun ξ t => Q0cand P φm φp side ξ t (p₀ t)
theorem eventuallyEq_Qm_Qcand (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (q : Fixed P φm φp p₀ Qm Qp) {t x : ℝ} (hx : x < 0) :
    (fun z => Qm z t) =ᶠ[𝓝 x] (QcandField P φm φp p₀ .minus · t) := by
  filter_upwards [Iic_mem_nhds hx] with z hz
  exact ((Q0cand_identify i q z t).1 hz).symm
theorem eventuallyEq_Qp_Qcand (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (q : Fixed P φm φp p₀ Qm Qp) {t x : ℝ} (hx : 0 < x) :
    (fun z => Qp z t) =ᶠ[𝓝 x] (QcandField P φm φp p₀ .plus · t) := by
  filter_upwards [Ici_mem_nhds hx] with z hz
  exact ((Q0cand_identify i q z t).2 hz).symm
theorem Hm_congr_minus (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (q : Fixed P φm φp p₀ Qm Qp) {t x : ℝ} (hx : x < 0) :
    Hm P E φm Qm x t = Hm P E φm (QcandField P φm φp p₀ .minus) x t := by
  have hev := eventuallyEq_Qm_Qcand (t := t) i q hx
  have hval : (fun z => Qm z t) x = (QcandField P φm φp p₀ .minus · t) x := hev.self_of_nhds
  have hder : deriv (fun z => Qm z t) x
      = deriv (QcandField P φm φp p₀ .minus · t) x := hev.deriv_eq
  simp only [Hm, WeightedSource.profileSource, QcandField, hval, hder]
theorem Hp_congr_plus (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (q : Fixed P φm φp p₀ Qm Qp) {t x : ℝ} (hx : 0 < x) :
    Hp P E φp Qp x t = Hp P E φp (QcandField P φm φp p₀ .plus) x t := by
  have hev := eventuallyEq_Qp_Qcand (t := t) i q hx
  have hval : (fun z => Qp z t) x = (QcandField P φm φp p₀ .plus · t) x := hev.self_of_nhds
  have hder : deriv (fun z => Qp z t) x
      = deriv (QcandField P φm φp p₀ .plus · t) x := hev.deriv_eq
  simp only [Hp, WeightedSource.profileSource, QcandField, hval, hder]
theorem massM_congr (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (q : Fixed P φm φp p₀ Qm Qp) (t : ℝ) :
    massM (Hm P E φm Qm) t = massM (Hm P E φm (QcandField P φm φp p₀ .minus)) t := by
  have hint : (∫ x in Iic (0 : ℝ), Hm P E φm Qm x t)
      = ∫ x in Iic (0 : ℝ), Hm P E φm (QcandField P φm φp p₀ .minus) x t := by
    apply MeasureTheory.setIntegral_congr_ae measurableSet_Iic
    filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr (by simp : volume ({0} : Set ℝ) = 0)]
      with x hx hxI
    have hx0 : x ≠ 0 := by simpa using hx
    exact Hm_congr_minus i q (lt_of_le_of_ne hxI hx0)
  simpa only [massM] using hint
theorem massP_congr (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (q : Fixed P φm φp p₀ Qm Qp) (t : ℝ) :
    massP (Hp P E φp Qp) t = massP (Hp P E φp (QcandField P φm φp p₀ .plus)) t := by
  have hint : (∫ x in Ioi (0 : ℝ), Hp P E φp Qp x t)
      = ∫ x in Ioi (0 : ℝ), Hp P E φp (QcandField P φm φp p₀ .plus) x t := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi ?_
    intro x hx
    exact Hp_congr_plus i q hx
  simpa only [massP] using hint
end Rev128SecondOrderBarrier
