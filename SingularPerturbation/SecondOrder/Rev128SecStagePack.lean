import SingularPerturbation.SecondOrder.Rev128SecChi
import SingularPerturbation.SecondOrder.Rev128SecQ1FreeTail

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
structure StageScales where
  q : ℝ
  q' : ℝ
  r_com : ℝ
  d_com : ℝ
  C_com : ℝ
  κ_com : ℝ
  cutoffK : ℝ
noncomputable def StageScales.install (S : StageScales) (P : EquationData) (φm φp : Field)
    (E : ℝ) (remaining : Pieces) : Pieces :=
  { remaining with
    Q0 := Q0cand P φm φp
    Q1 := Q1cand P φm φp S.q S.q' E
    q0 := q0Full P φm φp E
    mu := muSide P φm φp E
    outer2 := outer2Frozen P φm φp E
    chi := chiCand P S.d_com S.cutoffK }
structure StageLaws (P : EquationData) (φm φp Qm Qp : Field) (p₀ : ℝ → ℝ)
    (E : ℝ) (D : Pieces) (r Ctail κ d q q' : ℝ) : Prop where
  tube_inside : ∀ t p, |p-p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t
  p1_c2 : ContDiff ℝ 2 (p1 P φm φp Qm Qp E)
  Q0_identify : ∀ ξ t, (ξ ≤ 0 → D.Q0 .minus ξ t (p₀ t) = Qm ξ t) ∧ (0 ≤ ξ → D.Q0 .plus ξ t (p₀ t) = Qp ξ t)
  Q0_boundary : ∀ side t p, |p-p₀ t| < r → D.Q0 side 0 t p = p - outer φm φp side (P.x0 t) t
  Q0_ode : ∀ side ξ t p, ξ ∈ layerDomain side → |p-p₀ t| < r → familyXiXi (layerDomain side) (D.Q0 side) ξ t p =
    sideA P side (outer φm φp side (P.x0 t) t + D.Q0 side ξ t p) (P.x0 t) t 0 * familyXi (layerDomain side) (D.Q0 side) ξ t p
  Q0_parameter_bridge : ∀ side ξ t p, ξ ∈ layerDomain side → |p-p₀ t| < r → familyP (D.Q0 side) ξ t p =
    familyXi (layerDomain side) (D.Q0 side) ξ t p / familyXi (layerDomain side) (D.Q0 side) 0 t p
  Phi0_lower : ∀ side t p, |p-p₀ t| < r → d ≤ familyXi (layerDomain side) (D.Q0 side) 0 t p
  Q0_parameter_regular : ∀ side, ContDiffOn ℝ 3 (FullJets.pack (D.Q0 side)) (layerDomain side ×ˢ parameterDomain p₀ r)
  Q0_family_class : ∀ side, FamilyClass (layerDomain side) p₀ r (D.Q0 side)
  Q0_periodic : ∀ side ξ t p, ξ ∈ layerDomain side → |p-p₀ t| < r → D.Q0 side ξ (t+P.T) p = D.Q0 side ξ t p
  outer2_regular : ∀ side, ParabolicC21On (D.outer2 side) (sideOpen P side)
  outer2_boundary : ∀ t, D.outer2 .minus (-1) t = 0 ∧ D.outer2 .plus 1 t = 0
  outer_periodic : ∀ side x t, (x,t) ∈ sideDomain P side → D.outer2 side x (t+P.T) = D.outer2 side x t ∧ D.mu side x (t+P.T) = D.mu side x t
  mu_regular : ∀ side, ParabolicC21On (D.mu side) (sideOpen P side)
  outer2_equation : Rev15.StrictSideMargin P φm φp → ∀ side x t, (x,t) ∈ sideOpen P side →
    sideA P side (outer φm φp side x t) x t 0 * dx (D.outer2 side) x t +
    (derivWithin (fun u => sideA P side u x t 0) (Icc P.stateLo P.stateHi) (outer φm φp side x t) * dx (outer φm φp side) x t +
     derivWithin (fun u => sideF P side u x t 0) (Icc P.stateLo P.stateHi) (outer φm φp side x t)) * D.outer2 side x t =
    coeff 2 (fun s => physicalResidual (sideA P side) (sideF P side) s (fun y z => outer φm φp side y z + s * regular1 P φm φp E side y z) x t)
  outer2_source_limit : Rev15.StrictSideMargin P φm φp → ∀ side x t, (x,t) ∈ sideOpen P side → Tendsto
    (fun s => physicalResidual (sideA P side) (sideF P side) s (fun y z => outer φm φp side y z + s * regular1 P φm φp E side y z) x t / s ^ 2)
    (𝓝[>] (0:ℝ)) (𝓝 (coeff 2 (fun s => physicalResidual (sideA P side) (sideF P side) s (fun y z => outer φm φp side y z + s * regular1 P φm φp E side y z) x t)))
  q0_boundary : ∀ side t p, |p-p₀ t| < r → D.q0 side 0 t p = -D.mu side (P.x0 t) t
  q0_periodic : ∀ side ξ t p, ξ ∈ layerDomain side → |p-p₀ t| < r → D.q0 side ξ (t+P.T) p = D.q0 side ξ t p
  q0_equations : ∀ side ξ t p, ξ ∈ layerDomain side → |p-p₀ t| < r →
    layerLinearOp P φm φp D side (D.q0 side) ξ t p = D.mu side (P.x0 t) t * layerAx P φm φp side ξ t p ∧
    layerLinearOp P φm φp D side (fun y u v => D.mu side (P.x0 u) u + D.q0 side y u v) ξ t p = 0
  q0_family_class : ∀ side, FamilyClass (layerDomain side) p₀ r (D.q0 side)
  q0_regular : ∀ side, ContDiffOn ℝ 1 (FullJets.pack (D.q0 side)) (layerDomain side ×ˢ parameterDomain p₀ r)
  Q0_tail : ∀ side ξ t p, ξ ∈ layerDomain side → |p-p₀ t| < r → ∀ a b c : ℕ, a+b+c ≤ 3 →
    |familyJet (layerDomain side) (D.Q0 side) a b c ξ t p| ≤ Ctail * Real.exp (-κ * |ξ|)
  q0_tail : ∀ side ξ t p, ξ ∈ layerDomain side → |p-p₀ t| < r → ∀ a b c : ℕ, a ≤ 2 → b+c ≤ 1 →
    |familyJet (layerDomain side) (D.q0 side) a b c ξ t p| ≤ Ctail * Real.exp (-κ * |ξ|)
  cutoff_regular : ∀ side, ParabolicC21On (D.chi side) (sideOpen P side)
  cutoff_range : ∀ side z, z ∈ sideDomain P side → D.chi side z.1 z.2 ∈ Icc 0 1
  cutoff_near : ∀ side x t, (x,t) ∈ sideDomain P side → |x-P.x0 t| ≤ d → D.chi side x t = 1
  cutoff_outer : ∀ t, D.chi .minus (-1) t = 0 ∧ D.chi .plus 1 t = 0
  cutoff_outer_near : ∀ side x t, (x,t) ∈ sideDomain P side → |x-outerEndpoint side| ≤ d → D.chi side x t = 0
  cutoff_periodic : ∀ side x t, (x,t) ∈ sideDomain P side → D.chi side x (t+P.T) = D.chi side x t
  cutoff_derivatives : ∀ side x t, (x,t) ∈ sideDomain P side → |dx (D.chi side) x t| + |dxx (D.chi side) x t| + |dt (D.chi side) x t| ≤ Ctail
  Q1_parameter_regular : ∀ side, ContDiffOn ℝ 2 (FullJets.pack (D.Q1 side)) (layerDomain side ×ˢ parameterDomain p₀ r)
  Q1_family_class : ∀ side, FamilyClass (layerDomain side) p₀ r (D.Q1 side)
  Q1_equation : ∀ side x t p, x ∈ layerDomain side → |p-p₀ t| < r →
    layerLinearOp P φm φp D side (D.Q1 side) x t p = Q1actual P φm φp q q' E side x t p
  Q1_tail : ∀ side x t p, x ∈ layerDomain side → |p-p₀ t| < r → ∀ a b c : ℕ, a+b+c ≤ 2 →
    |familyJet (layerDomain side) (D.Q1 side) a b c x t p| ≤ Ctail * Real.exp (-κ * |x|)
  Q1_boundary : ∀ side t p, |p-p₀ t| < r → D.Q1 side 0 t p = -regular1 P φm φp E side (P.x0 t) t
  Q1_periodic : ∀ side ξ t p, ξ ∈ layerDomain side → |p-p₀ t| < r → D.Q1 side ξ (t+P.T) p = D.Q1 side ξ t p
  Q1_fixed_bridge : ∀ side ξ t, ξ ∈ layerDomain side → fixedLayer1 P φm φp Qm Qp E side ξ t =
    D.Q1 side ξ t (p₀ t) + p1 P φm φp Qm Qp E t * familyP (D.Q0 side) ξ t (p₀ t)
structure StagePack (P : EquationData) (φm φp Qm Qp : Field) (p₀ : ℝ → ℝ) (E : ℝ) extends StageScales where
  pos : 0 < q ∧ 0 < q' ∧ 0 < r_com ∧ 0 < d_com ∧ 0 < C_com ∧ 0 < κ_com ∧ 0 < cutoffK
  gap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t
  radius_le : r_com ≤ min (q/2) (q'/2)
  laws : ∀ remaining, StageLaws P φm φp Qm Qp p₀ E (toStageScales.install P φm φp E remaining) r_com C_com κ_com d_com q q'
private theorem restrictClass {J : Set ℝ} {p₀ : ℝ → ℝ} {r R : ℝ} {F : Family} (h : r ≤ R) (H : FamilyClass J p₀ R F) : FamilyClass J p₀ r F := by
  have sub : J ×ˢ parameterDomain p₀ r ⊆ J ×ˢ parameterDomain p₀ R := fun _ hz => ⟨hz.1,lt_of_lt_of_le hz.2 h⟩
  exact ⟨H.joint_c1.mono sub,H.xi_c1.mono sub,fun x t p hx hp => H.has_xi x t p hx (hp.trans_le h),
    fun x t p hx hp => H.has_xixi x t p hx (hp.trans_le h),H.continuous_xixi.mono sub⟩
variable {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
private noncomputable def opCarrier (Q : Side → Family) : Pieces :=
  ⟨fun _ => 0,Q,Q,Q,fun _ => 0,Q,fun s _ => Q s,fun _ => 0,0,0⟩
private theorem pack_nonempty (i : SecondBarrierInputsSimple P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp) :
    Nonempty (StagePack P φm φp Qm Qp p₀ E) := by
  obtain ⟨q,q',d,r,hq,hq',gap,hd,hr,tube,phi⟩ := exists_layer_tail_data i
  obtain ⟨re,hre,eqs⟩ := q0Full_equations i (opCarrier (Q0cand P φm φp)) (fun _ => rfl)
  obtain ⟨C,κ,hC,hκ,tail⟩ := exists_q0Full_tail_all i hq hq' gap hd tube phi
  obtain ⟨B,b,hB,hb,lead⟩ := exists_Q0cand_tail_all i hq hq' gap hd tube phi
  obtain ⟨A,a₁,hA,ha₁,first⟩ := exists_Q1cand_tail_all i hq hq' gap hd tube phi
  obtain ⟨ρ,hρ,hρ1,ρb⟩ := exists_rho i
  obtain ⟨X,_,Xb⟩ := exists_deriv_bound i
  let k := (1-ρ)/4
  let w := min d ((1-ρ)/8)
  let R := min re (min r (min (q/2) (q'/2)))
  let Z := 60/k + 720/k^2 + 60/k*X
  obtain ⟨hw',hk,sep⟩ := chi_separation hρ hρ1
  have hw : 0 < w := lt_min hd hw'
  have hsep : w+k ≤ 1-w-ρ := by dsimp [w,k]; linarith [min_le_right d ((1-ρ)/8)]
  have hsmall : R ≤ min r (min (q/2) (q'/2)) := min_le_right _ _
  have hR : 0 < R := lt_min hre (lt_min hr (lt_min (half_pos hq) (half_pos hq')))
  have hh := hsmall.trans (min_le_right _ _)
  have tube' t p (hp : |p-p₀ t| < R) := tube t p (hp.trans_le (hsmall.trans (min_le_left _ _)))
  have zero (side : Side) {x t : ℝ} (hx : (x,t) ∈ sideDomain P side) (h : |x-outerEndpoint side| ≤ w) := chi_cutoff_outer ρb hk hw hsep side hx h
  obtain ⟨L,hL,l,hl,bl⟩ := Hfam_decay_minus i hq hq' gap
  obtain ⟨U,hU,u,hu,bu⟩ := HfamP_decay i hq hq' gap
  let Csrc := max L U
  let ks := min l u
  have srcL p t x (hx : x ≤ 0) : |Hfam (E := E) P φm φp q q' p x t| ≤ Csrc * Real.exp (-ks * |x|) :=
    (exp_bound_rate (min_le_left l u) hL.le x (bl t p x hx)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have srcP p t x (hx : 0 ≤ x) : |HfamP P φm φp q q' E p x t| ≤ Csrc * Real.exp (-ks * x) := by
    simpa only [abs_of_nonneg hx] using (exp_bound_rate (min_le_right l u) hU.le x (bu t p x hx)).trans
      (mul_le_mul_of_nonneg_right (le_max_right L U) (Real.exp_pos _).le)
  have hCs : 0 ≤ Csrc := hL.le.trans (le_max_left _ _)
  have hks : 0 < ks := lt_min hl hu
  let S : StageScales := ⟨q,q',R,w,max (max (max C B) A) Z,min (min κ b) a₁,k⟩
  have hCB : max C B ≤ S.C_com := (le_max_left (max C B) A).trans (le_max_left _ _)
  have hCcom := (le_max_left C B).trans hCB
  have hBcom := (le_max_right C B).trans hCB
  have hAcom : A ≤ S.C_com := (le_max_right (max C B) A).trans (le_max_left _ _)
  have hκb : S.κ_com ≤ min κ b := min_le_left _ _
  refine ⟨⟨S,⟨hq,hq',hR,hw,hC.trans_le hCcom,lt_min (lt_min hκ hb) ha₁,hk⟩,gap,hh,?_⟩⟩
  intro remaining
  refine {
    tube_inside := tube', p1_c2 := p1_c2 i fixed, Q0_identify := Q0cand_identify i fixed
    Q0_boundary := fun side t p hp => Q0cand_boundary i side t p (tube' t p hp).1 (tube' t p hp).2
    Q0_ode := fun side x t p hx hp => Q0cand_ode i side x t p hx (tube' t p hp).1 (tube' t p hp).2
    Q0_parameter_bridge := fun side x t p hx hp => Q0cand_parameter_bridge i side x t p hx (tube' t p hp).1 (tube' t p hp).2
    Phi0_lower := fun side t p hp => (min_le_left _ _).trans (phi side t p (hp.trans_le (hsmall.trans (min_le_left _ _))))
    Q0_parameter_regular := fun side z hz => (Q0cand_contDiffAt i (side := side) (ξ₀ := z.1) hz.1 (tube' _ _ hz.2)).contDiffWithinAt
    Q0_family_class := Q0cand_familyClass i tube'
    Q0_periodic := fun side x t p _ _ => Q0cand_periodic i side x t p
    outer2_regular := outer2Frozen_regular i, outer2_boundary := outer2Frozen_boundary i
    outer_periodic := fun side x t hx => ⟨outer2Frozen_periodic i side x t hx,mu_periodic i side x t hx⟩
    mu_regular := mu_regular i, outer2_equation := outer2Frozen_equation i, outer2_source_limit := outer2Frozen_source_limit i
    q0_boundary := fun side t p hp => q0Full_boundary i side (tube' t p hp)
    q0_periodic := fun side x t p hx hp => q0Full_periodic i side hx (tube' t p hp)
    q0_equations := fun side x t p hx hp => eqs side x t p hx (hp.trans_le (min_le_left _ _))
    q0_family_class := fun side => restrictClass hsmall (q0Full_familyClass i hq hq' gap tube side)
    q0_regular := fun side => (restrictClass hsmall (q0Full_familyClass i hq hq' gap tube side)).joint_c1
    Q0_tail := fun side x t p hx hp a j c hj => (exp_bound_rate (hκb.trans (min_le_right κ b)) hB.le x (lead side x t p hx (hp.trans_le hsmall) a j c hj)).trans (mul_le_mul_of_nonneg_right hBcom (Real.exp_pos _).le)
    q0_tail := fun side x t p hx hp a j c ha hjc => (exp_bound_rate (hκb.trans (min_le_left κ b)) hC.le x (tail side x t p hx (hp.trans_le hsmall) a j c ha hjc)).trans (mul_le_mul_of_nonneg_right hCcom (Real.exp_pos _).le)
    cutoff_regular := chi_regular i hk, cutoff_range := fun side z _ => chi_range hk hw side z.1 z.2
    cutoff_near := fun side _ _ _ h => chi_near hk side h, cutoff_outer_near := fun side _ _ hx h => zero side hx h
    cutoff_periodic := fun side x t _ => chi_periodic i side x t
    cutoff_derivatives := fun side x t hx => (chi_derivatives i (d := w) hk Xb side x t hx).trans (le_max_right _ _)
    cutoff_outer := fun t => ?_
    Q1_parameter_regular := fun side => (Q1cand_parameter_regular i hq hq' gap hd tube phi side).mono (fun _ hz => ⟨hz.1,lt_of_lt_of_le hz.2 hsmall⟩)
    Q1_family_class := fun side => restrictClass hsmall (Q1cand_familyClass i hq hq' gap hd tube phi side)
    Q1_equation := fun side x t p hx hp => Q1cand_equation i hq hq' gap tube (S.install P φm φp E remaining) (fun _ => rfl) side x t p hx (hp.trans_le hsmall)
    Q1_tail := fun side x t p hx hp a j c hj => (exp_bound_rate (min_le_right (min κ b) a₁) hA.le x (first side x t p hx (hp.trans_le hsmall) a j c hj)).trans (mul_le_mul_of_nonneg_right hAcom (Real.exp_pos _).le)
    Q1_boundary := fun side t p _ => Q1cand_boundary i hq hq' gap p hCs hks (srcL p) (srcP p) side t
    Q1_periodic := fun side x t p hx _ => Q1cand_periodic i hq hq' gap p hCs hks (srcL p) (srcP p) side x hx t
    Q1_fixed_bridge := Q1_fixed_bridge i hq hq' gap hh hR fixed hCs hks (fun t => srcL (p₀ t)) (fun t => srcP (p₀ t)) }
  have h := i.toInputs.h.geometry.interface_inside t
  exact ⟨zero .minus (show (-1,t) ∈ leftClosed P.x0 from ⟨le_rfl,h.1.le⟩) (by simpa [outerEndpoint] using hw.le),
    zero .plus (show (1,t) ∈ rightClosed P.x0 from ⟨h.2.le,le_rfl⟩) (by simpa [outerEndpoint] using hw.le)⟩
noncomputable def stagePack (i : SecondBarrierInputsSimple P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp) :
    StagePack P φm φp Qm Qp p₀ E := Classical.choice (pack_nonempty i fixed)
end Rev128SecondOrderBarrier
