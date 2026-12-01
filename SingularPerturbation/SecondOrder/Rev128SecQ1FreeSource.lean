import SingularPerturbation.SecondOrder.Rev128SecQ1FreeEquation

open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstJet DiplomPhysical.Pullback.FirstMatch
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder FullJets Nine MassBounds Tail20
namespace FreeQ1
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
variable (T : Tube P φm φp p₀) (i : SecondBarrierInputsSimple P φm φp p₀ E) (s : Side)
noncomputable def corr (P : EquationData) (φm φp : Field) (E : ℝ) : Side → ℝ → ℝ
  | .minus => Vm P E φm
  | .plus => Vp P E φp
noncomputable def slot (P : EquationData) (φm φp : Field) (E : ℝ) (s : Side) (v : BoxPoint) := co (Function.uncurry (phiA P (axisField P E s v))) (state P φm φp s)
noncomputable def weight (P : EquationData) (φm φp : Field) (E : ℝ) (s : Side) (z : X) :=
  slot P φm φp E s ((1,0,0),0) z * (z.1 * slopeT P φm φp s z.2.1 + corr P φm φp E s z.2.1) + z.1 * slot P φm φp E s ((0,1,0),0) z + slot P φm φp E s ((0,0,0),1) z - speedT P z.2.1
noncomputable def src (P : EquationData) (φm φp : Field) (E : ℝ) (s : Side) (z : X) :=
  weight P φm φp E s z * ph P φm φp s z + Kfun P φm φp s (state P φm φp s z,z.2.1)
include i in
theorem actual_eq {x t p : ℝ} (ok : OK T s x t p) : Q1actual P φm φp T.q T.q' E s x t p = src P φm φp E s (x,t,p) := by
  have he := Q1_clamp_slice i T.hq T.hq' T.gap s ok.2
  have hv := congrFun he x
  have hp := T.inPhase ok.2
  have hφ : deriv (fun y => Qcl P φm φp T.q T.q' s y t p) x = ph P φm φp s (x,t,p) := by
    rw [ph_eq i s ok.1 hp,he]; exact (derivWithin_eq_deriv_of_hasDerivAt (layerDomain_uniqueDiff s ok.1) (Q0slice_xi_hasDerivAt i s ok.1 hp)).symm
  let u := state P φm φp s (x,t,p)
  have hu : u ∈ Icc P.stateLo P.stateHi := st_mem T i s ok
  have hgeo := i.h.geometry.interface_inside t
  have hx : (P.x0 t,t) ∈ sideDomain P s := by cases s <;> first | exact interface_mem_left i t | exact interface_mem_right i t
  have hε : (0:ℝ) ∈ Icc 0 E := ⟨le_rfl,i.hE.le⟩
  have hs : {y : ℝ | (y,t) ∈ sideDomain P s} = sideInterval P s t := by cases s <;> rfl
  have hUs : UniqueDiffWithinAt ℝ {y : ℝ | (y,t) ∈ sideDomain P s} (P.x0 t) := by
    rw [hs]; cases s with
    | minus => exact uniqueDiffOn_Icc hgeo.1 _ ⟨hgeo.1.le,le_rfl⟩
    | plus => exact uniqueDiffOn_Icc hgeo.2 _ ⟨le_rfl,hgeo.2.le⟩
  have hU : slot P φm φp E s ((1,0,0),0) (x,t,p) = _ := boxJet_state i s hu hx hε
  have hX : slot P φm φp E s ((0,1,0),0) (x,t,p) = _ := boxJet_space i s hu hx hε hUs
  have hE : slot P φm φp E s ((0,0,0),1) (x,t,p) = _ := boxJet_eps i s hu hx hε
  rw [hs] at hX
  have hn : sideA P s (outerT P φm φp s t) (P.x0 t) t 0 ≠ 0 := outerCoeff_ne_zero i s t
  have H := LayerSourceJet.sideSource_eq (A := sideA P s) (f := sideF P s) (S := sideInterval P s t) (Y := Icc P.stateLo P.stateHi) (E := E) (ξ := x) (v := corr P φm φp E s t) (speed := deriv P.x0 t) (q := Q0cand P φm φp s x t p) (Φ := ph P φm φp s (x,t,p)) hn
  unfold src weight; rw [hU,hX,hE]
  apply Eq.trans _ H |>.trans ?_
  · cases s <;> dsimp only [Q1actual,Hfam,HfamP,Hm,Hp,WeightedSource.profileSource] <;> first
    | change Qfam P φm φp T.q T.q' .minus p x t = _ at hv; change deriv (fun y => Qfam P φm φp T.q T.q' .minus p y t) x = _ at hφ; rw [hv,hφ]; rfl
    | rw [hv,hφ]; rfl
  · dsimp only [co,Kfun,Function.uncurry,Kreg,phiA,slopeField,speedT,u,state,pack]; unfold LayerSourceJet.slope slopeT; simp only [ptET,full,outerT]; ring
include i in
theorem src_cd {x t p : ℝ} (ok : OK T s x t p) : ContDiffAt ℝ 2 (src P φm φp E s) (x,t,p) := by
  have hp := T.inPhase ok.2
  have htime : ContDiff ℝ 3 (fun z : X => z.2.1) := by fun_prop
  have hz : ContDiffAt ℝ 3 (state P φm φp s) (x,t,p) := ((outerT_contDiff i s).comp htime).contDiffAt.add (Q0cand_contDiffAt i ok.1 hp)
  let f := fun z : X => (state P φm φp s z,z.2.1)
  have hm : Strip P ∈ 𝓝 (f (x,t,p)) := stateStrip_mem_nhds (t := t) (Q0cand_amp_mem i hp.1 hp.2 ok.1)
  have hc {j : ℝ × ℝ → ℝ} (h : ContDiffOn ℝ 2 j (Strip P)) : ContDiffAt ℝ 2 (co j (state P φm φp s)) (x,t,p) :=
    (h.contDiffAt hm).comp (f := f) _ ((hz.prodMk htime.contDiffAt).of_le (by norm_num))
  have hj (v : BoxPoint) : ContDiffAt ℝ 2 (slot P φm φp E s v) (x,t,p) := hc (axis_sp i s v).cd
  have hv : ContDiff ℝ 2 (corr P φm φp E s) := by cases s <;> first | exact Vm_contDiff_two i | exact Vp_contDiff_two i
  have Ht := htime.of_le (m := 2) (by norm_num)
  have w1 := (hj ((1,0,0),0)).mul ((contDiffAt_fst.mul ((slopeT_contDiff_two i s).comp Ht).contDiffAt).add (hv.comp Ht).contDiffAt)
  have w2 := w1.add (contDiffAt_fst.mul (hj ((0,1,0),0)))
  have hw := (w2.add (hj ((0,0,0),1))).sub ((speedT_contDiff_two i).comp Ht).contDiffAt
  exact (hw.mul (ph_cd i s ok.1 hp)).add (hc ((Kreg_contDiffOn i s).of_le (m := 2) (by norm_num)))
end FreeQ1
end Rev128SecondOrderBarrier
