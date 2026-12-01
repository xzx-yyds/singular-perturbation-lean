import SingularPerturbation.SecondOrder.Rev128SecQ0Full

open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstJet DiplomPhysical.Pullback.FirstMatch
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
namespace FullJets
abbrev X := ℝ × (ℝ × ℝ)
def pack (F : Family) (z : X) := F z.1 z.2.1 z.2.2
noncomputable def ph (P : EquationData) (φm φp : Field) (s : Side) (z : X) :=
  fderiv ℝ (pack (Q0cand P φm φp s)) z (1,0,0)
noncomputable def g (P : EquationData) (φm φp : Field) (s : Side) (z : X) :=
  pack (layerA P φm φp s) z - layerAbar P φm φp s z.2.1
noncomputable def ratio (P : EquationData) (φm φp : Field) (s : Side) (z : X) :=
  g P φm φp s z / ph P φm φp s z
noncomputable def sol (P : EquationData) (φm φp : Field) (s : Side) (z : X) :=
  ph P φm φp s z * (z.1 * ∫ v in (0:ℝ)..1, ratio P φm φp s (v*z.1,z.2))
theorem ph_eq (i : SecondBarrierInputsSimple P φm φp p₀ E) (s : Side) {z : X} (hz : z.1 ∈ layerDomain s)
    (hp : traceM P φm z.2.1 < z.2.2 ∧ z.2.2 < traceP P φp z.2.1) :
    ph P φm φp s z = pack (layerPhi P φm φp s) z :=
  (familyXi_eq_fderiv (F := pack (Q0cand P φm φp s)) (layerDomain_uniqueDiff s hz)
    ((Q0cand_contDiffAt i hz hp).differentiableAt (by norm_num))).symm
theorem ph_cd (i : SecondBarrierInputsSimple P φm φp p₀ E) (s : Side) {z : X} (hz : z.1 ∈ layerDomain s)
    (hp : traceM P φm z.2.1 < z.2.2 ∧ z.2.2 < traceP P φp z.2.1) :
    ContDiffAt ℝ 2 (ph P φm φp s) z := ((Q0cand_contDiffAt i hz hp).fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
theorem g_cd (i : SecondBarrierInputsSimple P φm φp p₀ E) (s : Side) {z : X} (hz : z.1 ∈ layerDomain s)
    (hp : traceM P φm z.2.1 < z.2.2 ∧ z.2.2 < traceP P φp z.2.1) : ContDiffAt ℝ 2 (g P φm φp s) z := by
  have ht : ContDiff ℝ 3 (fun w : X => w.2.1) := by fun_prop
  have hu := ((outerT_contDiff i s).comp ht).contDiffAt.add (Q0cand_contDiffAt i hz hp)
  have hcoef : ContDiffOn ℝ 3 (full (sideA P s)) (boxSet P E s) := by
    cases s <;> first | exact i.hAm4.of_le (by norm_num) | exact i.hAp4.of_le (by norm_num)
  have hφ := (phiA_contDiffOn i s hcoef).contDiffAt
    (stateStrip_mem_nhds (t := z.2.1) (Q0cand_amp_mem i hp.1 hp.2 hz))
  have hv : ContDiffAt ℝ 3 (pack (layerA P φm φp s)) z := by
    have hcomp := hφ.comp (f := fun w : X => (outerT P φm φp s w.2.1 + Q0cand P φm φp s w.1 w.2.1 w.2.2,w.2.1)) z (hu.prodMk ht.contDiffAt)
    exact hcomp
  exact (hv.sub (((valAe_contDiff_three i s).comp ht).contDiffAt)).of_le (by norm_num)
theorem mul_mem (s : Side) {v x : ℝ} (hv : 0 ≤ v) (hx : x ∈ layerDomain s) : v*x ∈ layerDomain s := by
  cases s with
  | minus => exact mul_nonpos_of_nonneg_of_nonpos hv hx
  | plus => exact mul_nonneg hv hx
theorem sol_cd (i : SecondBarrierInputsSimple P φm φp p₀ E) (s : Side) {z : X} (hz : z.1 ∈ layerDomain s)
    (hp : traceM P φm z.2.1 < z.2.2 ∧ z.2.2 < traceP P φp z.2.1)
    (hn : ∀ y ∈ layerDomain s, layerPhi P φm φp s y z.2.1 z.2.2 ≠ 0) : ContDiffAt ℝ 2 (sol P φm φp s) z := by
  apply (ph_cd i s hz hp).mul
  apply contDiffAt_fst.mul
  apply contDiffAt_unitIntegral 2
  intro v hv
  let w : X := (v*z.1,z.2)
  have hw : w.1 ∈ layerDomain s := mul_mem s hv.1 hz
  have he := ph_eq i s (z := w) hw hp
  have hd : ContDiffAt ℝ 2 (ratio P φm φp s) w :=
    (g_cd i s hw hp).div (ph_cd i s hw hp) (he ▸ hn _ hw)
  exact hd.comp (v,z) (show ContDiffAt ℝ 2 (fun a : ℝ × X => (a.1*a.2.1,a.2.2)) (v,z) by fun_prop)
theorem q0Part_eq_sol (i : SecondBarrierInputsSimple P φm φp p₀ E) (s : Side) {z : X}
    (hz : z.1 ∈ layerDomain s) (hp : traceM P φm z.2.1 < z.2.2 ∧ z.2.2 < traceP P φp z.2.1) :
    pack (q0Part P φm φp E s) z = muSide P φm φp E s (P.x0 z.2.1) z.2.1 * sol P φm φp s z := by
  unfold pack q0Part sol
  rw [ph_eq i s hz hp, ← mul_assoc]; congr 1
  rw [← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_right (fun y => ratio P φm φp s (y,z.2)),zero_mul,one_mul]
  apply intervalIntegral.integral_congr
  intro y hy
  dsimp only [ratio,g,pack]
  rw [ph_eq i s (z := (y,z.2)) (layerPath_sub s hz hy) hp]; rfl
theorem familyClass_of_weighted {J : Set ℝ} {r : ℝ} {G H : Family} {m : ℝ → ℝ}
    (hJ : UniqueDiffOn ℝ J) (h : FamilyClass J p₀ r H)
    (hm : ContDiff ℝ 1 m) (heq : ∀ x ∈ J, ∀ t p, |p-p₀ t| < r → G x t p = m t * H x t p) :
    FamilyClass J p₀ r G := by
  have hc : ContDiffOn ℝ 1 (fun z : X => m z.2.1) (J ×ˢ parameterDomain p₀ r) := (hm.comp (show ContDiff ℝ 1 (fun z : X => z.2.1) from contDiff_fst.comp contDiff_snd)).contDiffOn
  have hx {x t p : ℝ} (hx : x ∈ J) (hp : |p-p₀ t| < r) :
      HasDerivWithinAt (fun y => G y t p) (m t * familyXi J H x t p) J x :=
    ((h.has_xi x t p hx hp).const_mul (m t)).congr (fun y hy => heq y hy t p hp) (heq x hx t p hp)
  have h1 {x t p : ℝ} (hξ : x ∈ J) (hp : |p-p₀ t| < r) : familyXi J G x t p = m t * familyXi J H x t p := (hx hξ hp).derivWithin (hJ x hξ)
  have hxx {x t p : ℝ} (hξ : x ∈ J) (hp : |p-p₀ t| < r) :
      HasDerivWithinAt (fun y => familyXi J G y t p) (m t * familyXiXi J H x t p) J x :=
    ((h.has_xixi x t p hξ hp).const_mul (m t)).congr (fun _ hy => h1 hy hp) (h1 hξ hp)
  have h2 {x t p : ℝ} (hξ : x ∈ J) (hp : |p-p₀ t| < r) : familyXiXi J G x t p = m t * familyXiXi J H x t p := (hxx hξ hp).derivWithin (hJ x hξ)
  exact ⟨(hc.mul h.joint_c1).congr (fun z hz => heq _ hz.1 _ _ hz.2),
    (hc.mul h.xi_c1).congr (fun _ hz => h1 hz.1 hz.2),
    fun _ _ _ hξ hp => h1 hξ hp ▸ hx hξ hp,
    fun _ _ _ hξ hp => h2 hξ hp ▸ hxx hξ hp,
    (hc.continuousOn.mul h.continuous_xixi).congr (fun _ hz => h2 hz.1 hz.2)⟩
end FullJets
open FullJets
theorem q0Full_familyClass (i : SecondBarrierInputsSimple P φm φp p₀ E) {q q' r : ℝ}
    (hq : 0 < q) (hq' : 0 < q') (hg : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t)
    (ht : ∀ t p, |p-p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t) (s : Side) :
    FamilyClass (layerDomain s) p₀ (min r (min (q/2) (q'/2))) (q0Full P φm φp E s) := by
  let R := min r (min (q/2) (q'/2))
  let H := fun z : X => sol P φm φp s z - pack (familyP (Q0cand P φm φp s)) z
  have ht' t p (hp : |p-p₀ t| < R) := ht t p (hp.trans_le (min_le_left _ _))
  have hs : ContDiffOn ℝ 2 (sol P φm φp s) (layerDomain s ×ˢ parameterDomain p₀ R) := fun z hz =>
    (sol_cd i s hz.1 (ht' _ _ hz.2) (fun y hy => (familyXi_Q0cand_pos i hq hq' hg ht hz.2 s hy).ne')).contDiffWithinAt
  have hH : ContDiffOn ℝ 2 H (layerDomain s ×ˢ parameterDomain p₀ R) := hs.sub (familyP_Q0cand_contDiffOn i ht' s)
  have hJ : UniqueDiffOn ℝ (layerDomain s) := fun _ hx => layerDomain_uniqueDiff s hx
  apply familyClass_of_weighted hJ (familyClass_of_contDiffOn_two hJ hH) (muTrace_contDiff i s)
  intro x hx t p hp
  have he := q0Part_eq_sol i s (z := (x,t,p)) hx (ht' _ _ hp)
  change q0Part P φm φp E s x t p = _ at he
  unfold q0Full q0Hom q0cand; rw [he]; dsimp only [H,pack]; ring
theorem q0Full_regular (i : SecondBarrierInputsSimple P φm φp p₀ E) {q q' r : ℝ}
    (hq : 0 < q) (hq' : 0 < q') (hg : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t)
    (ht : ∀ t p, |p-p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t) (s : Side) :
    ContDiffOn ℝ 1 (pack (q0Full P φm φp E s)) (layerDomain s ×ˢ parameterDomain p₀ (min r (min (q/2) (q'/2)))) :=
  (q0Full_familyClass i hq hq' hg ht s).joint_c1
end Rev128SecondOrderBarrier
