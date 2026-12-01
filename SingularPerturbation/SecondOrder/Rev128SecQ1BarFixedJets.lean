import SingularPerturbation.SecondOrder.Rev128SecQ1BarLowerCancel

set_option autoImplicit false
set_option linter.unusedSimpArgs false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularSideSolver DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.SideJets ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
private theorem q1FixedBase_sub_outer (D : Pieces) (side : Side) (σ s ξ t q : ℝ) :
    q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E) D side σ s ξ t q =
      outerBarrierBase P φm φp E D side σ s ξ t 0 + D.Q0 side ξ t q +
        s * D.Q1 side ξ t q + s ^ 2 * (D.Q2 side ξ t q + σ * D.q0 side ξ t q) := by
  simp only [q1FixedBase, outerBarrierBase]
theorem q1FixedBase_xi_hasDerivWithin
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (σ s ξ t q : ℝ)
    (hq : |q - p₀ t| < (c4StagePack i4 fixed).r_com)
    (hseg : ∀ z ∈ layerDomain side ∩ Ioo (ξ - 1) (ξ + 1),
      (P.x0 t + s * z, t) ∈ sideDomain P side) :
    let D := c4StagePiecesQ2P2 i4 fixed remaining
    let D0 := q1OuterPieces D σ
    ∀ z ∈ layerDomain side ∩ Ioo (ξ - 1) (ξ + 1),
      HasDerivWithinAt (fun y => q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E)
        D side σ s y t q)
        (familyXi (layerDomain side) (centerBase P φm φp E D0 side s) z t q +
          familyXi (layerDomain side) (D.Q0 side) z t q +
          s * familyXi (layerDomain side) (D.Q1 side) z t q +
          s ^ 2 * (familyXi (layerDomain side) (D.Q2 side) z t q +
            σ * familyXi (layerDomain side) (D.q0 side) z t q))
        (layerDomain side ∩ Ioo (ξ - 1) (ξ + 1)) z := by
  intro D D0 z hz
  have i := i4.toSimple
  obtain ⟨_, _, _, _, L⟩ := c4StagePack_exists_Q2P2StageLaws i4 fixed remaining
  let K : Set ℝ := layerDomain side ∩ Ioo (ξ - 1) (ξ + 1)
  have hO := q1OuterPieces_outer2_contDiffOn i4 fixed remaining side σ
  have hKmem : K ∈ 𝓝[layerDomain side] z := mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Ioo (ξ - 1) (ξ + 1), Ioo_mem_nhds hz.2.1 hz.2.2, fun u hu => ⟨hu.2, hu.1⟩⟩
  have hreg := regPoly_xi_hasDeriv (P := P) (side := side) (D := D0) (K := K)
    (s := s) (ξ := z) (t := t) i hO hseg hz hKmem
  have hzero := q1Zero_familyClass side p₀ (c4StagePack i4 fixed).r_com
  have hd0 : derivWithin (fun _ : ℝ => (0 : ℝ)) (layerDomain side) z = 0 :=
    (hasDerivWithinAt_const z (layerDomain side) (0 : ℝ)).derivWithin (layerDomain_uniqueDiff side hz.1)
  have hc0 : familyXi (layerDomain side) (centerBase P φm φp E D0 side s) z t q =
      s * (derivWithin (fun y => outer φm φp side y t) (sideInterval P side t) (P.x0 t + s * z) +
        s * derivWithin (fun y => regular1 P φm φp E side y t) (sideInterval P side t) (P.x0 t + s * z) +
        s ^ 2 * derivWithin (fun y => D0.outer2 side y t) (sideInterval P side t) (P.x0 t + s * z)) := by
    have H := centerBase_xi_full (D := D0) (K := K) (s := s) (ξ := z) (t := t) (p := q)
      (r := (c4StagePack i4 fixed).r_com) i hO hzero hzero hz.1 hseg hz hKmem hq
    simp only [familyXi, D0, q1OuterPieces, hd0, mul_zero, add_zero, zero_add] at H ⊢
    exact H
  have hreg_eq : (fun y => regPoly P φm φp E D0 side s (P.x0 t + s * y) t) =
      fun y => outerBarrierBase P φm φp E D side σ s y t 0 := by
    funext y; simp only [regPoly, outerBarrierBase, D0, q1OuterPieces]; ring
  have hout' : HasDerivWithinAt (fun y => outerBarrierBase P φm φp E D side σ s y t 0)
      (familyXi (layerDomain side) (centerBase P φm φp E D0 side s) z t q) K z := by
    rw [hc0, ← hreg_eq]
    exact hreg.mono inter_subset_left
  have h0 := ((L.stageLaws.Q0_family_class side).has_xi z t q hz.1 hq).mono (inter_subset_left : K ⊆ layerDomain side)
  have h1 := ((L.stageLaws.Q1_family_class side).has_xi z t q hz.1 hq).mono (inter_subset_left : K ⊆ layerDomain side)
  have h2 := ((L.family_class_Q2 side).has_xi z t q hz.1 hq).mono (inter_subset_left : K ⊆ layerDomain side)
  have hq0 := ((L.stageLaws.q0_family_class side).has_xi z t q hz.1 hq).mono (inter_subset_left : K ⊆ layerDomain side)
  have H := ((hout'.add h0).add (h1.const_mul s)).add ((h2.add (hq0.const_mul σ)).const_mul (s ^ 2))
  exact H.congr
    (fun y _ => by dsimp only [Pi.add_apply]; exact q1FixedBase_sub_outer D side σ s y t q)
    (by dsimp only [Pi.add_apply]; exact q1FixedBase_sub_outer D side σ s z t q)
theorem c4StagePack_q1FixedBase_derivs_ev
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (σ : ℝ) {ξ t p : ℝ}
    (hξ : ξ ∈ layerDomain side) (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    let D := c4StagePiecesQ2P2 i4 fixed remaining
    let l : ℝ → ℝ := fun s => level P φm φp Qm Qp E D σ s t p
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      |l s - p₀ t| < (c4StagePack i4 fixed).r_com ∧
      (familyXi (layerDomain side) (q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E) D side σ s) ξ t (l s) -
        familyXi (layerDomain side) (outerBarrierBase P φm φp E D side σ s) ξ t p =
        familyXi (layerDomain side) (D.Q0 side) ξ t (l s) +
          s * familyXi (layerDomain side) (D.Q1 side) ξ t (l s) +
          s ^ 2 * (familyXi (layerDomain side) (D.Q2 side) ξ t (l s) +
            σ * familyXi (layerDomain side) (D.q0 side) ξ t (l s))) ∧
      (familyXiXi (layerDomain side) (q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E) D side σ s) ξ t (l s) -
        familyXiXi (layerDomain side) (outerBarrierBase P φm φp E D side σ s) ξ t p =
        familyXiXi (layerDomain side) (D.Q0 side) ξ t (l s) +
          s * familyXiXi (layerDomain side) (D.Q1 side) ξ t (l s) +
          s ^ 2 * (familyXiXi (layerDomain side) (D.Q2 side) ξ t (l s) +
            σ * familyXiXi (layerDomain side) (D.q0 side) ξ t (l s))) ∧
      (deriv (fun τ => q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E) D side σ s ξ τ (l s)) t -
        deriv (fun τ => outerBarrierBase P φm φp E D side σ s ξ τ p) t =
        familyT (D.Q0 side) ξ t (l s) + s * familyT (D.Q1 side) ξ t (l s) +
          s ^ 2 * (familyT (D.Q2 side) ξ t (l s) + σ * familyT (D.q0 side) ξ t (l s))) ∧
      (deriv (fun q => q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E) D side σ s ξ t q) (l s) =
        familyP (D.Q0 side) ξ t (l s) + s * familyP (D.Q1 side) ξ t (l s) +
          s ^ 2 * (familyP (D.Q2 side) ξ t (l s) + σ * familyP (D.q0 side) ξ t (l s))) := by
  let D := c4StagePiecesQ2P2 i4 fixed remaining
  let D0 := q1OuterPieces D σ
  let l : ℝ → ℝ := fun s => level P φm φp Qm Qp E D σ s t p
  have i := i4.toSimple
  obtain ⟨_, _, _, _, L⟩ := c4StagePack_exists_Q2P2StageLaws i4 fixed remaining
  have hp0c : Continuous p₀ := (contDiff_p0 i).continuous
  have hU := isOpen_parameterDomain hp0c (c4StagePack i4 fixed).r_com
  have hL : Tendsto l (𝓝[>] (0 : ℝ)) (𝓝 p) := by
    have hc : Continuous l := by unfold l Rev127ReviewPlanSecondOrder.level; fun_prop
    simpa [l, Rev127ReviewPlanSecondOrder.level] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hltube : ∀ᶠ s in 𝓝[>] (0 : ℝ), |l s - p₀ t| < (c4StagePack i4 fixed).r_com :=
    hL.eventually ((continuous_const.prodMk continuous_id : Continuous fun q : ℝ => (t, q)).continuousAt.preimage_mem_nhds
      (hU.mem_nhds hp))
  have hseg : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z ∈ layerDomain side ∩ Ioo (ξ - 1) (ξ + 1),
      (P.x0 t + s * z, t) ∈ sideDomain P side :=
    eventually_segment_mem_sideDomain i
  have hO := q1OuterPieces_outer2_contDiffOn i4 fixed remaining side σ
  have hzero := q1Zero_familyClass side p₀ (c4StagePack i4 fixed).r_com
  have hS1 := sideDx_contDiffOn_one_regular1 i (side := side) (t := t)
  have hS2 := q1OuterPieces_sideDx_contDiffOn i4 fixed remaining side σ t
  have hO_t := q1Outer_time_hasDeriv i4 fixed remaining side σ (ξ := ξ) (t := t) (p := p) hξ
  let K : Set ℝ := layerDomain side ∩ Ioo (ξ - 1) (ξ + 1)
  have hξK : ξ ∈ K := ⟨hξ, ⟨by linarith, by linarith⟩⟩
  have hKmem : ∀ w ∈ K, K ∈ 𝓝[layerDomain side] w := by
    intro w hw
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Ioo (ξ - 1) (ξ + 1), Ioo_mem_nhds hw.2.1 hw.2.2, fun u hu => ⟨hu.2, hu.1⟩⟩
  have hKnh : K ∈ 𝓝[layerDomain side] ξ := hKmem ξ hξK
  have hud : UniqueDiffWithinAt ℝ (layerDomain side) ξ := layerDomain_uniqueDiff side hξ
  filter_upwards [hltube, hseg, hO_t] with s hls hs htO
  have hout_eq : (fun z => centerBase P φm φp E D0 side s z t (l s)) =
      fun z => outerBarrierBase P φm φp E D side σ s z t 0 := by
    funext z; exact q1OuterPieces_centerBase D side σ s z t (l s)
  have hout_p : (fun z => outerBarrierBase P φm φp E D side σ s z t p) =
      fun z => outerBarrierBase P φm φp E D side σ s z t 0 := by
    funext z; simp only [outerBarrierBase]
  refine ⟨hls, ?_, ?_, ?_, ?_⟩
  · have hdx := (q1FixedBase_xi_hasDerivWithin i4 fixed remaining side σ s ξ t (l s) hls hs ξ hξK).mono_of_mem_nhdsWithin hKnh
    have hd := hdx.derivWithin hud
    have hfx : familyXi (layerDomain side) (outerBarrierBase P φm φp E D side σ s) ξ t p =
        familyXi (layerDomain side) (centerBase P φm φp E D0 side s) ξ t (l s) := by
      simp only [familyXi, hout_p, ← hout_eq]
    rw [hfx]
    simp only [familyXi] at hd ⊢
    rw [hd]
    ring
  · have hfn : EqOn (fun z => familyXi (layerDomain side)
        (q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E) D side σ s) z t (l s))
        (fun z => familyXi (layerDomain side) (centerBase P φm φp E D0 side s) z t (l s) +
          familyXi (layerDomain side) (D.Q0 side) z t (l s) +
          s * familyXi (layerDomain side) (D.Q1 side) z t (l s) +
          s ^ 2 * (familyXi (layerDomain side) (D.Q2 side) z t (l s) +
            σ * familyXi (layerDomain side) (D.q0 side) z t (l s))) K := by
      intro z hz
      have hz1 := (q1FixedBase_xi_hasDerivWithin i4 fixed remaining side σ s ξ t (l s) hls hs z hz).mono_of_mem_nhdsWithin
        (hKmem z hz)
      exact hz1.derivWithin (layerDomain_uniqueDiff side hz.1)
    have hout_xi := (centerBase_xixi_hasDeriv (D := D0) (K := K) (s := s) (ξ := ξ) (t := t) (p := l s)
      (r := (c4StagePack i4 fixed).r_com) i hO hzero hzero hS1 hS2 hs (fun _ hz => hz.1) hξK hKmem hls).mono (inter_subset_left : K ⊆ layerDomain side)
    have h0' := ((L.stageLaws.Q0_family_class side).has_xixi ξ t (l s) hξ hls).mono (inter_subset_left : K ⊆ layerDomain side)
    have h1' := ((L.stageLaws.Q1_family_class side).has_xixi ξ t (l s) hξ hls).mono (inter_subset_left : K ⊆ layerDomain side)
    have h2' := ((L.family_class_Q2 side).has_xixi ξ t (l s) hξ hls).mono (inter_subset_left : K ⊆ layerDomain side)
    have hq0' := ((L.stageLaws.q0_family_class side).has_xixi ξ t (l s) hξ hls).mono (inter_subset_left : K ⊆ layerDomain side)
    have hsum0 := ((hout_xi.add h0').add (h1'.const_mul s)).add ((h2'.add (hq0'.const_mul σ)).const_mul (s ^ 2))
    have hsum : HasDerivWithinAt (fun z => familyXi (layerDomain side)
        (q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E) D side σ s) z t (l s))
        ((familyXiXi (layerDomain side) (D0.Q0 side) ξ t (l s) +
          s * familyXiXi (layerDomain side) (D0.Q1 side) ξ t (l s) +
          s * (s * sideDx2 P side (outer φm φp side) t (P.x0 t + s * ξ) +
            s * (s * sideDx2 P side (regular1 P φm φp E side) t (P.x0 t + s * ξ)) +
            s ^ 2 * (s * sideDx2 P side (D0.outer2 side) t (P.x0 t + s * ξ)))) +
          familyXiXi (layerDomain side) (D.Q0 side) ξ t (l s) +
          s * familyXiXi (layerDomain side) (D.Q1 side) ξ t (l s) +
          s ^ 2 * (familyXiXi (layerDomain side) (D.Q2 side) ξ t (l s) +
            σ * familyXiXi (layerDomain side) (D.q0 side) ξ t (l s))) K ξ := by
      refine hsum0.congr (fun z hz => ?_) ?_
      · dsimp only [Pi.add_apply]; exact hfn hz
      · dsimp only [Pi.add_apply]; exact hfn hξK
    have hd2 := (hsum.mono_of_mem_nhdsWithin hKnh).derivWithin hud
    have hOxixi := (centerBase_xixi_hasDeriv (D := D0) (K := K) (s := s) (ξ := ξ) (t := t) (p := l s)
      (r := (c4StagePack i4 fixed).r_com) i hO hzero hzero hS1 hS2 hs (fun _ hz => hz.1) hξK hKmem hls).derivWithin hud
    have hfx : (fun z => familyXi (layerDomain side) (outerBarrierBase P φm φp E D side σ s) z t p) =
        fun z => familyXi (layerDomain side) (centerBase P φm φp E D0 side s) z t (l s) := by
      funext z; simp only [familyXi, hout_p, ← hout_eq]
    change familyXiXi (layerDomain side) _ ξ t (l s) -
        derivWithin (fun z => familyXi (layerDomain side) (outerBarrierBase P φm φp E D side σ s) z t p)
          (layerDomain side) ξ = _
    rw [hfx]
    simp only [familyXiXi, familyXi] at hd2 hOxixi ⊢
    rw [hd2, hOxixi]
    ring
  · have htO' := (show (fun τ => centerBase P φm φp E (q1OuterPieces D σ) side s ξ τ p) =
        fun τ => outerBarrierBase P φm φp E D side σ s ξ τ 0 from
      funext fun τ => q1OuterPieces_centerBase D side σ s ξ τ p) ▸ htO
    have hzmem : (ξ, (t, l s)) ∈ layerDomain side ×ˢ parameterDomain p₀ (c4StagePack i4 fixed).r_com := ⟨hξ, hls⟩
    have h0t := family_c_hasDerivAt_t hp0c hzmem ((L.stageLaws.Q0_family_class side).joint_c1 _ hzmem)
    have h1t := family_c_hasDerivAt_t hp0c hzmem ((L.stageLaws.Q1_family_class side).joint_c1 _ hzmem)
    have h2t := family_c_hasDerivAt_t hp0c hzmem ((L.family_class_Q2 side).joint_c1 _ hzmem)
    have hq0t := family_c_hasDerivAt_t hp0c hzmem ((L.stageLaws.q0_family_class side).joint_c1 _ hzmem)
    have htot := ((htO'.add h0t).add (h1t.const_mul s)).add ((h2t.add (hq0t.const_mul σ)).const_mul (s ^ 2))
    have hdL : deriv (fun τ => q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E) D side σ s ξ τ (l s)) t = _ :=
      (htot.congr_of_eventuallyEq (Eventually.of_forall fun τ => by
        dsimp only; exact q1FixedBase_sub_outer D side σ s ξ τ (l s))).deriv
    have hout_t_p : (fun τ => outerBarrierBase P φm φp E D side σ s ξ τ p) =
        fun τ => outerBarrierBase P φm φp E D side σ s ξ τ 0 := by
      funext τ; simp only [outerBarrierBase]
    rw [hdL, hout_t_p, htO'.deriv]
    dsimp only
    ring
  · have hzmem : (ξ, (t, l s)) ∈ layerDomain side ×ˢ parameterDomain p₀ (c4StagePack i4 fixed).r_com := ⟨hξ, hls⟩
    have h0p := family_c_hasDerivAt_p hzmem ((L.stageLaws.Q0_family_class side).joint_c1 _ hzmem)
    have h1p := family_c_hasDerivAt_p hzmem ((L.stageLaws.Q1_family_class side).joint_c1 _ hzmem)
    have h2p := family_c_hasDerivAt_p hzmem ((L.family_class_Q2 side).joint_c1 _ hzmem)
    have hq0p := family_c_hasDerivAt_p hzmem ((L.stageLaws.q0_family_class side).joint_c1 _ hzmem)
    have hconst : HasDerivAt (fun _ : ℝ => outerBarrierBase P φm φp E D side σ s ξ t 0) 0 (l s) :=
      hasDerivAt_const (l s) _
    have htot := ((hconst.add h0p).add (h1p.const_mul s)).add ((h2p.add (hq0p.const_mul σ)).const_mul (s ^ 2))
    have hdL : deriv (fun q => q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E) D side σ s ξ t q) (l s) = _ :=
      (htot.congr_of_eventuallyEq (Eventually.of_forall fun q => by
        dsimp only; exact q1FixedBase_sub_outer D side σ s ξ t q)).deriv
    rw [hdL]
    dsimp only
    ring
private theorem tendsto_family_level {F : ℝ → ℝ → ℝ → ℝ} {l : ℝ → ℝ}
    {side : Side} {ξ t p r : ℝ}
    (hF : FamilyClass (layerDomain side) p₀ r F) (hξ : ξ ∈ layerDomain side)
    (hp : |p - p₀ t| < r) (hp0 : Continuous p₀) (hl : Tendsto l (𝓝[>] (0 : ℝ)) (𝓝 p)) :
    Tendsto (fun s => F ξ t (l s)) (𝓝[>] (0 : ℝ)) (𝓝 (F ξ t p)) := by
  have hU := isOpen_parameterDomain hp0 r
  have hltube : ∀ᶠ s in 𝓝[>] (0 : ℝ), (ξ, (t, l s)) ∈ layerDomain side ×ˢ parameterDomain p₀ r :=
    (hl.eventually ((continuous_const.prodMk continuous_id : Continuous fun q : ℝ => (t, q)).continuousAt.preimage_mem_nhds
      (hU.mem_nhds hp))).mono (fun _ hs => ⟨hξ, hs⟩)
  have hct : ContinuousWithinAt (fun z : ℝ × (ℝ × ℝ) => F z.1 z.2.1 z.2.2)
      (layerDomain side ×ˢ parameterDomain p₀ r) (ξ, (t, p)) :=
    hF.joint_c1.continuousOn.continuousWithinAt ⟨hξ, hp⟩
  have hprod : Tendsto (fun s => (ξ, (t, l s))) (𝓝[>] (0 : ℝ)) (𝓝 (ξ, (t, p))) := by
    have h1 := (tendsto_const_nhds (x := ξ)).prodMk ((tendsto_const_nhds (x := t)).prodMk hl)
    simpa only [nhds_prod_eq] using h1
  exact hct.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hprod hltube)
private theorem continuousOn_family_slice {F : ℝ → ℝ → ℝ → ℝ}
    {side : Side} {ξ t p h0 r : ℝ}
    (hF : FamilyClass (layerDomain side) p₀ r F) (hξ : ξ ∈ layerDomain side)
    (hsub : ∀ q ∈ Icc (p - h0) (p + h0), |q - p₀ t| < r) :
    ContinuousOn (fun q => F ξ t q) (Icc (p - h0) (p + h0)) :=
  hF.joint_c1.continuousOn.comp
    (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
    (fun q hq => ⟨hξ, hsub q hq⟩)
private theorem q1FixedBase_hV_mem_boxT
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (σ : ℝ) {ξ t p : ℝ}
    (hξ : ξ ∈ layerDomain side) (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    let D := c4StagePiecesQ2P2 i4 fixed remaining
    let l : ℝ → ℝ := fun s => level P φm φp Qm Qp E D σ s t p
    ∀ᶠ s in 𝓝[>] (0 : ℝ), boxPath
      (fun r => q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E) D side σ r ξ t (l r))
      (polyX (P.x0 t) ξ) s ∈ boxT P E side t := by
  let D := c4StagePiecesQ2P2 i4 fixed remaining
  let l : ℝ → ℝ := fun s => level P φm φp Qm Qp E D σ s t p
  have i := i4.toSimple
  obtain ⟨_, _, _, _, L⟩ := c4StagePack_exists_Q2P2StageLaws i4 fixed remaining
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hl : Tendsto l (𝓝[>] (0 : ℝ)) (𝓝 p) := by
    have hc : Continuous l := by unfold l Rev127ReviewPlanSecondOrder.level; fun_prop
    simpa [l, Rev127ReviewPlanSecondOrder.level] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have ht0 := L.stageLaws.tube_inside t p hp
  have hup : outer φm φp side (P.x0 t) t + D.Q0 side ξ t p ∈ Ioo P.stateLo P.stateHi := by
    change outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p ∈ Ioo P.stateLo P.stateHi
    exact Q0cand_amp_mem i ht0.1 ht0.2 hξ
  have hp0c : Continuous p₀ := (contDiff_p0 i).continuous
  have hX0 : P.x0 t ∈ sideInterval P side t :=
    x0_mem_sideInterval (i4.toInputs.h.geometry.interface_inside t)
  have hφ : Tendsto (fun s => outer φm φp side (P.x0 t + s * ξ) t) (𝓝[>] 0)
      (𝓝 (outer φm φp side (P.x0 t) t)) :=
    ((slice_contDiffOn (outer_contDiffOn_three i side)).continuousOn.continuousWithinAt hX0).tendsto.comp
      (tendsto_ray_sideInterval i hξ)
  have h1 : Tendsto (fun s => regular1 P φm φp E side (P.x0 t + s * ξ) t) (𝓝[>] 0)
      (𝓝 (regular1 P φm φp E side (P.x0 t) t)) :=
    ((slice_contDiffOn (regular1_contDiffOn_one_closed i)).continuousOn.continuousWithinAt hX0).tendsto.comp
      (tendsto_ray_sideInterval i hξ)
  have h2 : Tendsto (fun s => D.outer2 side (P.x0 t + s * ξ) t) (𝓝[>] 0)
      (𝓝 (D.outer2 side (P.x0 t) t)) :=
    ((slice_contDiffOn (outer2Frozen_contDiffOn_one_closed i)).continuousOn.continuousWithinAt hX0).tendsto.comp
      (tendsto_ray_sideInterval i hξ)
  have hμ : Tendsto (fun s => D.mu side (P.x0 t + s * ξ) t) (𝓝[>] 0) (𝓝 (D.mu side (P.x0 t) t)) :=
    ((slice_contDiffOn (muSide_contDiffOn_one_closed i side)).continuousOn.continuousWithinAt hX0).tendsto.comp
      (tendsto_ray_sideInterval i hξ)
  have hQ0 := tendsto_family_level (L.stageLaws.Q0_family_class side) hξ hp hp0c hl
  have hQ1 := tendsto_family_level (L.stageLaws.Q1_family_class side) hξ hp hp0c hl
  have hQ2 := tendsto_family_level (L.family_class_Q2 side) hξ hp hp0c hl
  have hq0 := tendsto_family_level (L.stageLaws.q0_family_class side) hξ hp hp0c hl
  have H := (((((hφ.add (hid.mul h1)).add ((hid.pow 2).mul h2)).add hQ0).add (hid.mul hQ1)).add
    ((hid.pow 2).mul hQ2)).add (((hid.pow 2).const_mul σ).mul (hμ.add hq0))
  have hVlim : Tendsto (fun s => q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E) D side σ s ξ t (l s))
      (𝓝[>] (0 : ℝ)) (𝓝 (outer φm φp side (P.x0 t) t + D.Q0 side ξ t p)) := by
    have H' : Tendsto (fun x =>
        outer φm φp side (P.x0 t + x * ξ) t + x * regular1 P φm φp E side (P.x0 t + x * ξ) t +
          x ^ 2 * D.outer2 side (P.x0 t + x * ξ) t + D.Q0 side ξ t (l x) +
          x * D.Q1 side ξ t (l x) + x ^ 2 * D.Q2 side ξ t (l x) +
          σ * x ^ 2 * (D.mu side (P.x0 t + x * ξ) t + D.q0 side ξ t (l x)))
        (𝓝[>] (0 : ℝ)) (𝓝 (outer φm φp side (P.x0 t) t + D.Q0 side ξ t p)) := by
      convert H using 2
      dsimp only [D]
      ring
    refine H'.congr' ?_
    filter_upwards [] with s
    simp only [q1FixedBase, outerBarrierBase, centerBase, regPoly]
    ring
  have hstate := hVlim.eventually (Ioo_mem_nhds hup.1 hup.2)
  have hray := eventually_ray_mem_sideInterval i hξ (t := t)
  have heps : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Icc 0 E := by
    filter_upwards [self_mem_nhdsWithin, hid.eventually (Iio_mem_nhds i4.toInputs.hE)] with s hs1 hs2
    exact ⟨(show 0 < s from hs1).le, hs2.le⟩
  filter_upwards [hstate, hray, heps] with s hs hx he
  exact ⟨⟨Ioo_subset_Icc_self hs, hx⟩, he⟩
theorem c4StagePack_q1FixedBase_A_peano3
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (σ : ℝ) {ξ t p : ℝ}
    (hξ : ξ ∈ layerDomain side) (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    let D := c4StagePiecesQ2P2 i4 fixed remaining
    let l : ℝ → ℝ := fun s => level P φm φp Qm Qp E D σ s t p
    let e := outer φm φp side (P.x0 t) t
    let h := sideDx P side (outer φm φp side) t (P.x0 t)
    let j := sideDx2 P side (outer φm φp side) t (P.x0 t)
    let j3 := derivWithin (sideDx2 P side (outer φm φp side) t) (sideInterval P side t) (P.x0 t)
    let w := regular1 P φm φp E side (P.x0 t) t
    let z := sideDx P side (regular1 P φm φp E side) t (P.x0 t)
    let z2 := sideDx2 P side (regular1 P φm φp E side) t (P.x0 t)
    let v := D.outer2 side (P.x0 t) t
    let m := D.mu side (P.x0 t) t
    let vx := sideDx P side (D.outer2 side) t (P.x0 t) + σ * sideDx P side (D.mu side) t (P.x0 t)
    let B3 := ξ * vx + (1 / 2 : ℝ) * ξ ^ 2 * z2 + (1 / 6 : ℝ) * ξ ^ 3 * j3
    Tendsto (fun s => (sideA P side (q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E) D side σ s ξ t (l s))
        (P.x0 t + s * ξ) t s -
      pathTaylor (boxT P E side t) (asl P side t) ((e + D.Q0 side ξ t (l s), P.x0 t), 0) ξ
        (ξ * h + w + D.Q1 side ξ t (l s))
        ((2 : ℝ)⁻¹ * ξ ^ 2 * j + ξ * z + v + σ * m + (D.Q2 side ξ t (l s) + σ * D.q0 side ξ t (l s)))
        B3 s) / s ^ 3)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let D := c4StagePiecesQ2P2 i4 fixed remaining
  let l : ℝ → ℝ := fun s => level P φm φp Qm Qp E D σ s t p
  have i := i4.toSimple
  obtain ⟨_, _, _, _, L⟩ := c4StagePack_exists_Q2P2StageLaws i4 fixed remaining
  let h0 : ℝ := ((c4StagePack i4 fixed).r_com - |p - p₀ t|) / 2
  have hh0 : 0 < h0 := by dsimp [h0]; linarith
  have hsub : ∀ q ∈ Icc (p - h0) (p + h0), |q - p₀ t| < (c4StagePack i4 fixed).r_com := by
    intro q hq
    have hq1 : |q - p| ≤ h0 := abs_le.mpr ⟨by linarith [hq.1], by linarith [hq.2]⟩
    calc |q - p₀ t| = |(q - p) + (p - p₀ t)| := by ring_nf
      _ ≤ |q - p| + |p - p₀ t| := abs_add_le _ _
      _ ≤ h0 + |p - p₀ t| := by linarith
      _ < (c4StagePack i4 fixed).r_com := by dsimp [h0]; linarith
  have hcQ0 := continuousOn_family_slice (L.stageLaws.Q0_family_class side) hξ hsub
  have hcQ1 := continuousOn_family_slice (L.stageLaws.Q1_family_class side) hξ hsub
  have hcQ2 := continuousOn_family_slice (L.family_class_Q2 side) hξ hsub
  have hcq0 := continuousOn_family_slice (L.stageLaws.q0_family_class side) hξ hsub
  have hu0 : ∀ q ∈ Icc (p - h0) (p + h0),
      outer φm φp side (P.x0 t) t + D.Q0 side ξ t q ∈ Ioo P.stateLo P.stateHi := by
    intro q hq
    have ht' := L.stageLaws.tube_inside t q (hsub q hq)
    change outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t q ∈ Ioo P.stateLo P.stateHi
    exact Q0cand_amp_mem i ht'.1 ht'.2 hξ
  have hl : Tendsto l (𝓝[>] (0 : ℝ)) (𝓝 p) := by
    have hc : Continuous l := by unfold l Rev127ReviewPlanSecondOrder.level; fun_prop
    simpa [l, Rev127ReviewPlanSecondOrder.level] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hpeanoP := q1FixedBase_peano3_of (D := D) (side := side) (σ := σ) (ξ := ξ) (t := t) (p := p)
    i (outer2Frozen_contDiffOn_one_closed i) (muSide_contDiffOn_one_closed i side) hξ
  have hV : Tendsto (fun s => (q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E) D side σ s ξ t (l s) -
      polyV (outer φm φp side (P.x0 t) t + D.Q0 side ξ t (l s))
        (ξ * sideDx P side (outer φm φp side) t (P.x0 t) + regular1 P φm φp E side (P.x0 t) t + D.Q1 side ξ t (l s))
        ((2 : ℝ)⁻¹ * ξ ^ 2 * sideDx2 P side (outer φm φp side) t (P.x0 t) +
          ξ * sideDx P side (regular1 P φm φp E side) t (P.x0 t) +
          D.outer2 side (P.x0 t) t + σ * D.mu side (P.x0 t) t +
          (D.Q2 side ξ t (l s) + σ * D.q0 side ξ t (l s)))
        (ξ * (sideDx P side (D.outer2 side) t (P.x0 t) + σ * sideDx P side (D.mu side) t (P.x0 t)) +
          (1 / 2 : ℝ) * ξ ^ 2 * sideDx2 P side (regular1 P φm φp E side) t (P.x0 t) +
          (1 / 6 : ℝ) * ξ ^ 3 * derivWithin (sideDx2 P side (outer φm φp side) t) (sideInterval P side t) (P.x0 t)) s) / s ^ 3)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine hpeanoP.congr' ?_
    filter_upwards [] with s
    rw [q1FixedBase_sub_polyV_indep D side σ s ξ t (l s) p]
  have hVbox := q1FixedBase_hV_mem_boxT i4 fixed remaining side σ hξ hp
  have H := boxPath_peano_transfer_uniform3 i side (asl_contDiffOn i side t) hξ hh0
    (continuousOn_const.add hcQ0) (continuousOn_const.add hcQ1)
    (continuousOn_const.add (hcQ2.add (continuousOn_const.mul hcq0))) continuousOn_const
    hu0 hl hVbox hV
  simpa [asl, boxPath, polyX] using H
theorem c4StagePack_q1FixedBase_Af_peano2
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (σ : ℝ) {ξ t p : ℝ}
    (hξ : ξ ∈ layerDomain side) (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    let D := c4StagePiecesQ2P2 i4 fixed remaining
    let l : ℝ → ℝ := fun s => level P φm φp Qm Qp E D σ s t p
    let e := outer φm φp side (P.x0 t) t
    let h := sideDx P side (outer φm φp side) t (P.x0 t)
    let j := sideDx2 P side (outer φm φp side) t (P.x0 t)
    let w := regular1 P φm φp E side (P.x0 t) t
    let z := sideDx P side (regular1 P φm φp E side) t (P.x0 t)
    let v := D.outer2 side (P.x0 t) t
    let m := D.mu side (P.x0 t) t
    Tendsto (fun s => (sideA P side (q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E) D side σ s ξ t (l s))
        (P.x0 t + s * ξ) t s -
      (asl P side t ((e + D.Q0 side ξ t (l s), P.x0 t), 0) +
        s * pathJet1 (boxT P E side t) (ξ * h + w + D.Q1 side ξ t (l s)) ξ (asl P side t)
          ((e + D.Q0 side ξ t (l s), P.x0 t), 0) +
        s ^ 2 * pathSecond (boxT P E side t) (asl P side t) ((e + D.Q0 side ξ t (l s), P.x0 t), 0) ξ
          (ξ * h + w + D.Q1 side ξ t (l s))
          ((2 : ℝ)⁻¹ * ξ ^ 2 * j + ξ * z + v + σ * m + (D.Q2 side ξ t (l s) + σ * D.q0 side ξ t (l s))))) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    Tendsto (fun s => (sideF P side (q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E) D side σ s ξ t (l s))
        (P.x0 t + s * ξ) t s -
      (fsl P side t ((e + D.Q0 side ξ t (l s), P.x0 t), 0) +
        s * pathJet1 (boxT P E side t) (ξ * h + w + D.Q1 side ξ t (l s)) ξ (fsl P side t)
          ((e + D.Q0 side ξ t (l s), P.x0 t), 0) +
        s ^ 2 * pathSecond (boxT P E side t) (fsl P side t) ((e + D.Q0 side ξ t (l s), P.x0 t), 0) ξ
          (ξ * h + w + D.Q1 side ξ t (l s))
          ((2 : ℝ)⁻¹ * ξ ^ 2 * j + ξ * z + v + σ * m + (D.Q2 side ξ t (l s) + σ * D.q0 side ξ t (l s))))) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let D := c4StagePiecesQ2P2 i4 fixed remaining
  let l : ℝ → ℝ := fun s => level P φm φp Qm Qp E D σ s t p
  have i := i4.toSimple
  obtain ⟨_, _, _, _, L⟩ := c4StagePack_exists_Q2P2StageLaws i4 fixed remaining
  let h0 : ℝ := ((c4StagePack i4 fixed).r_com - |p - p₀ t|) / 2
  have hh0 : 0 < h0 := by dsimp [h0]; linarith
  have hsub : ∀ q ∈ Icc (p - h0) (p + h0), |q - p₀ t| < (c4StagePack i4 fixed).r_com := by
    intro q hq
    have hq1 : |q - p| ≤ h0 := abs_le.mpr ⟨by linarith [hq.1], by linarith [hq.2]⟩
    calc |q - p₀ t| = |(q - p) + (p - p₀ t)| := by ring_nf
      _ ≤ |q - p| + |p - p₀ t| := abs_add_le _ _
      _ ≤ h0 + |p - p₀ t| := by linarith
      _ < (c4StagePack i4 fixed).r_com := by dsimp [h0]; linarith
  have hcQ0 := continuousOn_family_slice (L.stageLaws.Q0_family_class side) hξ hsub
  have hcQ1 := continuousOn_family_slice (L.stageLaws.Q1_family_class side) hξ hsub
  have hcQ2 := continuousOn_family_slice (L.family_class_Q2 side) hξ hsub
  have hcq0 := continuousOn_family_slice (L.stageLaws.q0_family_class side) hξ hsub
  have hu0 : ∀ q ∈ Icc (p - h0) (p + h0),
      outer φm φp side (P.x0 t) t + D.Q0 side ξ t q ∈ Ioo P.stateLo P.stateHi := by
    intro q hq
    have ht' := L.stageLaws.tube_inside t q (hsub q hq)
    change outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t q ∈ Ioo P.stateLo P.stateHi
    exact Q0cand_amp_mem i ht'.1 ht'.2 hξ
  have hl : Tendsto l (𝓝[>] (0 : ℝ)) (𝓝 p) := by
    have hc : Continuous l := by unfold l Rev127ReviewPlanSecondOrder.level; fun_prop
    simpa [l, Rev127ReviewPlanSecondOrder.level] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hpeanoP := q1FixedBase_peano3_of (D := D) (side := side) (σ := σ) (ξ := ξ) (t := t) (p := p)
    i (outer2Frozen_contDiffOn_one_closed i) (muSide_contDiffOn_one_closed i side) hξ
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hV3 : Tendsto (fun s => (q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E) D side σ s ξ t (l s) -
      polyV (outer φm φp side (P.x0 t) t + D.Q0 side ξ t (l s))
        (ξ * sideDx P side (outer φm φp side) t (P.x0 t) + regular1 P φm φp E side (P.x0 t) t + D.Q1 side ξ t (l s))
        ((2 : ℝ)⁻¹ * ξ ^ 2 * sideDx2 P side (outer φm φp side) t (P.x0 t) +
          ξ * sideDx P side (regular1 P φm φp E side) t (P.x0 t) +
          D.outer2 side (P.x0 t) t + σ * D.mu side (P.x0 t) t +
          (D.Q2 side ξ t (l s) + σ * D.q0 side ξ t (l s)))
        (ξ * (sideDx P side (D.outer2 side) t (P.x0 t) + σ * sideDx P side (D.mu side) t (P.x0 t)) +
          (1 / 2 : ℝ) * ξ ^ 2 * sideDx2 P side (regular1 P φm φp E side) t (P.x0 t) +
          (1 / 6 : ℝ) * ξ ^ 3 * derivWithin (sideDx2 P side (outer φm φp side) t) (sideInterval P side t) (P.x0 t)) s) / s ^ 3)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine hpeanoP.congr' ?_
    filter_upwards [] with s
    rw [q1FixedBase_sub_polyV_indep D side σ s ξ t (l s) p]
  have hV2 : Tendsto (fun s => (q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E) D side σ s ξ t (l s) -
      polyV (outer φm φp side (P.x0 t) t + D.Q0 side ξ t (l s))
        (ξ * sideDx P side (outer φm φp side) t (P.x0 t) + regular1 P φm φp E side (P.x0 t) t + D.Q1 side ξ t (l s))
        ((2 : ℝ)⁻¹ * ξ ^ 2 * sideDx2 P side (outer φm φp side) t (P.x0 t) +
          ξ * sideDx P side (regular1 P φm φp E side) t (P.x0 t) +
          D.outer2 side (P.x0 t) t + σ * D.mu side (P.x0 t) t +
          (D.Q2 side ξ t (l s) + σ * D.q0 side ξ t (l s)))
        (ξ * (sideDx P side (D.outer2 side) t (P.x0 t) + σ * sideDx P side (D.mu side) t (P.x0 t)) +
          (1 / 2 : ℝ) * ξ ^ 2 * sideDx2 P side (regular1 P φm φp E side) t (P.x0 t) +
          (1 / 6 : ℝ) * ξ ^ 3 * derivWithin (sideDx2 P side (outer φm φp side) t) (sideInterval P side t) (P.x0 t)) s) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hm : Tendsto (fun s => s * ((q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E) D side σ s ξ t (l s) -
      polyV (outer φm φp side (P.x0 t) t + D.Q0 side ξ t (l s))
        (ξ * sideDx P side (outer φm φp side) t (P.x0 t) + regular1 P φm φp E side (P.x0 t) t + D.Q1 side ξ t (l s))
        ((2 : ℝ)⁻¹ * ξ ^ 2 * sideDx2 P side (outer φm φp side) t (P.x0 t) +
          ξ * sideDx P side (regular1 P φm φp E side) t (P.x0 t) +
          D.outer2 side (P.x0 t) t + σ * D.mu side (P.x0 t) t +
          (D.Q2 side ξ t (l s) + σ * D.q0 side ξ t (l s)))
        (ξ * (sideDx P side (D.outer2 side) t (P.x0 t) + σ * sideDx P side (D.mu side) t (P.x0 t)) +
          (1 / 2 : ℝ) * ξ ^ 2 * sideDx2 P side (regular1 P φm φp E side) t (P.x0 t) +
          (1 / 6 : ℝ) * ξ ^ 3 * derivWithin (sideDx2 P side (outer φm φp side) t) (sideInterval P side t) (P.x0 t)) s) / s ^ 3))
        (𝓝[>] 0) (𝓝 0) := by simpa using hid.mul hV3
    refine hm.congr' ?_
    filter_upwards [eventually_ne_zero_gt] with s hs
    field_simp
  have hVbox := q1FixedBase_hV_mem_boxT i4 fixed remaining side σ hξ hp
  constructor
  · have HA := boxPath_peano_transfer_uniform2 i side ((asl_contDiffOn i side t).of_le (by norm_num))
      hξ hh0 (continuousOn_const.add hcQ0) (continuousOn_const.add hcQ1)
      (continuousOn_const.add (hcQ2.add (continuousOn_const.mul hcq0))) continuousOn_const
      hu0 hl hVbox hV2
    simpa [asl, boxPath, polyX] using HA
  · have HF := boxPath_peano_transfer_uniform2 i side (fsl_contDiffOn i side t)
      hξ hh0 (continuousOn_const.add hcQ0) (continuousOn_const.add hcQ1)
      (continuousOn_const.add (hcQ2.add (continuousOn_const.mul hcq0))) continuousOn_const
      hu0 hl hVbox hV2
    simpa [fsl, boxPath, polyX] using HF
theorem c4StagePack_outerBarrierBase_Af_peano2
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (hm : DiplomPhysical.Pullback.Rev15.StrictSideMargin P φm φp)
    (side : Side) (σ : ℝ) {ξ t p : ℝ} (hξ : ξ ∈ layerDomain side) :
    let D := c4StagePiecesQ2P2 i4 fixed remaining
    let e := outer φm φp side (P.x0 t) t
    let h := sideDx P side (outer φm φp side) t (P.x0 t)
    let j := sideDx2 P side (outer φm φp side) t (P.x0 t)
    let w := regular1 P φm φp E side (P.x0 t) t
    let z := sideDx P side (regular1 P φm φp E side) t (P.x0 t)
    let v := D.outer2 side (P.x0 t) t
    let m := D.mu side (P.x0 t) t
    let B1 := ξ * h + w
    let B2 := (2 : ℝ)⁻¹ * ξ ^ 2 * j + ξ * z + v + σ * m
    Tendsto (fun s => (sideA P side (outerBarrierBase P φm φp E D side σ s ξ t p) (P.x0 t + s * ξ) t s -
      (asl P side t ((e, P.x0 t), 0) +
        s * pathJet1 (boxT P E side t) B1 ξ (asl P side t) ((e, P.x0 t), 0) +
        s ^ 2 * pathSecond (boxT P E side t) (asl P side t) ((e, P.x0 t), 0) ξ B1 B2)) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    Tendsto (fun s => (sideF P side (outerBarrierBase P φm φp E D side σ s ξ t p) (P.x0 t + s * ξ) t s -
      (fsl P side t ((e, P.x0 t), 0) +
        s * pathJet1 (boxT P E side t) B1 ξ (fsl P side t) ((e, P.x0 t), 0) +
        s ^ 2 * pathSecond (boxT P E side t) (fsl P side t) ((e, P.x0 t), 0) ξ B1 B2)) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let D := c4StagePiecesQ2P2 i4 fixed remaining
  have i := i4.toSimple
  have hx := i4.toInputs.h.geometry.interface_inside t
  have he : outer φm φp side (P.x0 t) t ∈ Ioo P.stateLo P.stateHi := by
    cases side with
    | minus => exact hm.left_strict t (P.x0 t) ⟨hx.1.le, le_rfl⟩
    | plus => exact hm.right_strict t (P.x0 t) ⟨le_rfl, hx.2.le⟩
  have hO := outer2Frozen_contDiffOn_one_closed i (side := side)
  have hμ := muSide_contDiffOn_one_closed i side
  have hφ := side_ray_taylor (F := outer φm φp side) (t := t) (n := 2) i
    (slice_contDiffOn ((outer_contDiffOn_three i side).of_le (by norm_num))) hξ
  have h1 := side_ray_taylor (F := regular1 P φm φp E side) (t := t) (n := 1) i
    (slice_contDiffOn (regular1_contDiffOn_one_closed i)) hξ
  have hX0 : P.x0 t ∈ sideInterval P side t := x0_mem_sideInterval hx
  have h2 : Tendsto (fun s => D.outer2 side (P.x0 t + s * ξ) t - D.outer2 side (P.x0 t) t)
      (𝓝[>] 0) (𝓝 0) := by
    have hlim := ((slice_contDiffOn hO).continuousOn.continuousWithinAt hX0).tendsto.comp
      (tendsto_ray_sideInterval i hξ)
    change Tendsto (fun s => outer2Frozen P φm φp E side (P.x0 t + s * ξ) t -
        outer2Frozen P φm φp E side (P.x0 t) t) (𝓝[>] 0) (𝓝 0)
    simpa using hlim.sub_const (outer2Frozen P φm φp E side (P.x0 t) t)
  have hm0 : Tendsto (fun s => D.mu side (P.x0 t + s * ξ) t - D.mu side (P.x0 t) t)
      (𝓝[>] 0) (𝓝 0) := by
    have hlim := ((slice_contDiffOn hμ).continuousOn.continuousWithinAt hX0).tendsto.comp
      (tendsto_ray_sideInterval i hξ)
    change Tendsto (fun s => muSide P φm φp E side (P.x0 t + s * ξ) t -
        muSide P φm φp E side (P.x0 t) t) (𝓝[>] 0) (𝓝 0)
    simpa using hlim.sub_const (muSide P φm φp E side (P.x0 t) t)
  rw [show (fun s => (outer φm φp side (P.x0 t + s * ξ) t -
      taylorWithinEval (fun y => outer φm φp side y t) 2 (sideInterval P side t) (P.x0 t)
        (P.x0 t + s * ξ)) / s ^ 2) = (fun s => (outer φm φp side (P.x0 t + s * ξ) t -
      (outer φm φp side (P.x0 t) t + s * (ξ * sideDx P side (outer φm φp side) t (P.x0 t)) +
        s ^ 2 * ((2 : ℝ)⁻¹ * ξ ^ 2 * sideDx2 P side (outer φm φp side) t (P.x0 t)))) / s ^ 2) from by
    funext s; rw [taylor_two_eval, iteratedDerivWithin_one, iterated_side_two]; simp [sideDx]; ring] at hφ
  simp only [pow_one] at h1
  rw [show (fun s => (regular1 P φm φp E side (P.x0 t + s * ξ) t -
      taylorWithinEval (fun y => regular1 P φm φp E side y t) 1 (sideInterval P side t) (P.x0 t)
        (P.x0 t + s * ξ)) / s) = (fun s => (regular1 P φm φp E side (P.x0 t + s * ξ) t -
      (regular1 P φm φp E side (P.x0 t) t +
        s * (ξ * sideDx P side (regular1 P φm φp E side) t (P.x0 t)))) / s) from by
    funext s; rw [taylor_one_eval, iteratedDerivWithin_one]; simp [sideDx]; ring] at h1
  let e := outer φm φp side (P.x0 t) t
  let h := sideDx P side (outer φm φp side) t (P.x0 t)
  let j := sideDx2 P side (outer φm φp side) t (P.x0 t)
  let w := regular1 P φm φp E side (P.x0 t) t
  let z := sideDx P side (regular1 P φm φp E side) t (P.x0 t)
  let v := D.outer2 side (P.x0 t) t
  let m := D.mu side (P.x0 t) t
  have hV2 : Tendsto (fun s => (outerBarrierBase P φm φp E D side σ s ξ t p -
      polyV e (ξ * h + w) ((2 : ℝ)⁻¹ * ξ ^ 2 * j + ξ * z + v + σ * m) 0 s) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have H : Tendsto (fun s => ((outer φm φp side (P.x0 t + s * ξ) t -
        (e + s * (ξ * h) + s ^ 2 * ((2 : ℝ)⁻¹ * ξ ^ 2 * j))) / s ^ 2 +
        (regular1 P φm φp E side (P.x0 t + s * ξ) t - (w + s * (ξ * z))) / s +
        (D.outer2 side (P.x0 t + s * ξ) t - v)) + σ * (D.mu side (P.x0 t + s * ξ) t - m))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using ((hφ.add h1).add h2).add (hm0.const_mul σ)
    refine H.congr' ?_
    filter_upwards [eventually_ne_zero_gt] with s hs
    simp only [outerBarrierBase, regPoly, polyV, e, h, j, w, z, v, m]
    field_simp
    ring
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hVbox : ∀ᶠ s in 𝓝[>] (0 : ℝ), boxPath
      (fun r => outerBarrierBase P φm φp E D side σ r ξ t p) (polyX (P.x0 t) ξ) s ∈ boxT P E side t := by
    have hVlim : Tendsto (fun s => outerBarrierBase P φm φp E D side σ s ξ t p) (𝓝[>] 0) (𝓝 e) := by
      have hpoly : Tendsto (fun s => polyV e (ξ * h + w) ((2 : ℝ)⁻¹ * ξ ^ 2 * j + ξ * z + v + σ * m) 0 s)
          (𝓝[>] 0) (𝓝 e) := by
        have H := (((tendsto_const_nhds (x := e)).add (hid.mul_const (ξ * h + w))).add
          ((hid.pow 2).mul_const ((2 : ℝ)⁻¹ * ξ ^ 2 * j + ξ * z + v + σ * m))).add
          ((hid.pow 3).mul_const (0 : ℝ))
        simpa [polyV] using H
      have hdiff0 : Tendsto (fun s => outerBarrierBase P φm φp E D side σ s ξ t p -
          polyV e (ξ * h + w) ((2 : ℝ)⁻¹ * ξ ^ 2 * j + ξ * z + v + σ * m) 0 s) (𝓝[>] 0) (𝓝 0) := by
        have hm' : Tendsto (fun s => s ^ 2 * ((outerBarrierBase P φm φp E D side σ s ξ t p -
            polyV e (ξ * h + w) ((2 : ℝ)⁻¹ * ξ ^ 2 * j + ξ * z + v + σ * m) 0 s) / s ^ 2))
            (𝓝[>] 0) (𝓝 0) := by simpa using (hid.pow 2).mul hV2
        refine hm'.congr' ?_
        filter_upwards [eventually_ne_zero_gt] with s hs
        field_simp
      simpa using hdiff0.add hpoly
    have hstate := hVlim.eventually (Ioo_mem_nhds he.1 he.2)
    have hray := eventually_ray_mem_sideInterval i hξ (t := t)
    have heps : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Icc 0 E := by
      filter_upwards [self_mem_nhdsWithin, hid.eventually (Iio_mem_nhds i4.toInputs.hE)] with s hs1 hs2
      exact ⟨(show 0 < s from hs1).le, hs2.le⟩
    filter_upwards [hstate, hray, heps] with s hs hx he
    exact ⟨⟨Ioo_subset_Icc_self hs, hx⟩, he⟩
  constructor
  · have HA := boxPath_peano_transfer_uniform2 (p := (0 : ℝ)) (l := fun _ => (0 : ℝ))
      i side ((asl_contDiffOn i side t).of_le (by norm_num))
      hξ one_pos continuousOn_const continuousOn_const continuousOn_const continuousOn_const
      (fun _ _ => he) (tendsto_const_nhds (x := (0 : ℝ))) hVbox hV2
    simpa [asl, boxPath, polyX] using HA
  · have HF := boxPath_peano_transfer_uniform2 (p := (0 : ℝ)) (l := fun _ => (0 : ℝ))
      i side (fsl_contDiffOn i side t)
      hξ one_pos continuousOn_const continuousOn_const continuousOn_const continuousOn_const
      (fun _ _ => he) (tendsto_const_nhds (x := (0 : ℝ))) hVbox hV2
    simpa [fsl, boxPath, polyX] using HF
theorem c4StagePack_outerBarrierBase_xi_taylor3
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (σ : ℝ) {ξ t p : ℝ} (hξ : ξ ∈ layerDomain side) :
    let D := c4StagePiecesQ2P2 i4 fixed remaining
    let h := sideDx P side (outer φm φp side) t (P.x0 t)
    let j := sideDx2 P side (outer φm φp side) t (P.x0 t)
    let phi3 := derivWithin (sideDx2 P side (outer φm φp side) t) (sideInterval P side t) (P.x0 t)
    let z := sideDx P side (regular1 P φm φp E side) t (P.x0 t)
    let v1xx := sideDx2 P side (regular1 P φm φp E side) t (P.x0 t)
    let vx := sideDx P side (D.outer2 side) t (P.x0 t) + σ * sideDx P side (D.mu side) t (P.x0 t)
    let D0 := h
    let D1 := z + ξ * j
    let D2 := vx + ξ * v1xx + (1 / 2 : ℝ) * ξ ^ 2 * phi3
    Tendsto (fun s => (familyXi (layerDomain side) (outerBarrierBase P φm φp E D side σ s) ξ t p -
      (s * D0 + s ^ 2 * D1 + s ^ 3 * D2)) / s ^ 3)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let D := c4StagePiecesQ2P2 i4 fixed remaining
  let D0p := q1OuterPieces D σ
  have i := i4.toSimple
  have hgeo := i4.toInputs.h.geometry.interface_inside
  have hx := hgeo t
  have hX0 : P.x0 t ∈ sideInterval P side t := x0_mem_sideInterval hx
  have hO := q1OuterPieces_outer2_contDiffOn i4 fixed remaining side σ
  have hzero := q1Zero_familyClass side p₀ (c4StagePack i4 fixed).r_com
  have hrpos : 0 < (c4StagePack i4 fixed).r_com := (c4StagePack i4 fixed).pos.2.2.1
  let K : Set ℝ := layerDomain side ∩ Ioo (ξ - 1) (ξ + 1)
  have hξK : ξ ∈ K := ⟨hξ, ⟨by linarith, by linarith⟩⟩
  have hKnh : K ∈ 𝓝[layerDomain side] ξ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Ioo (ξ - 1) (ξ + 1), Ioo_mem_nhds (by linarith) (by linarith), fun u hu => ⟨hu.2, hu.1⟩⟩
  have hseg := eventually_segment_mem_sideDomain i (side := side) (t := t) (ξ := ξ)
  have hφ2 := side_ray_taylor (F := fun y _ => sideDx P side (outer φm φp side) t y) (t := t) (n := 2) i
    (sideDx_contDiffOn hgeo (outer_contDiffOn_three i side) (by norm_num)) hξ
  have h11 := side_ray_taylor (F := fun y _ => sideDx P side (regular1 P φm φp E side) t y) (t := t) (n := 1) i
    (sideDx_contDiffOn_one_regular1 i) hξ
  have h20 : Tendsto (fun s => sideDx P side (D0p.outer2 side) t (P.x0 t + s * ξ) -
      sideDx P side (D0p.outer2 side) t (P.x0 t)) (𝓝[>] 0) (𝓝 0) := by
    have hlim := ((q1OuterPieces_sideDx_contDiffOn i4 fixed remaining side σ t).continuousOn.continuousWithinAt hX0).tendsto.comp
      (tendsto_ray_sideInterval i hξ)
    change Tendsto (fun s => sideDx P side ((q1OuterPieces (c4StagePiecesQ2P2 i4 fixed remaining) σ).outer2 side) t
        (P.x0 t + s * ξ) -
        sideDx P side ((q1OuterPieces (c4StagePiecesQ2P2 i4 fixed remaining) σ).outer2 side) t (P.x0 t)) (𝓝[>] 0) (𝓝 0)
    simpa using hlim.sub_const (sideDx P side ((q1OuterPieces (c4StagePiecesQ2P2 i4 fixed remaining) σ).outer2 side) t (P.x0 t))
  let h := sideDx P side (outer φm φp side) t (P.x0 t)
  let j := sideDx2 P side (outer φm φp side) t (P.x0 t)
  let phi3 := derivWithin (sideDx2 P side (outer φm φp side) t) (sideInterval P side t) (P.x0 t)
  let z := sideDx P side (regular1 P φm φp E side) t (P.x0 t)
  let v1xx := sideDx2 P side (regular1 P φm φp E side) t (P.x0 t)
  let vx := sideDx P side (D.outer2 side) t (P.x0 t) + σ * sideDx P side (D.mu side) t (P.x0 t)
  have hvx_eq : sideDx P side (D0p.outer2 side) t (P.x0 t) = vx := by
    have hd2 := ((slice_contDiffOn (outer2Frozen_contDiffOn_one_closed i (side := side))).differentiableOn
      (by norm_num) (P.x0 t) hX0).hasDerivWithinAt
    have hdm := ((slice_contDiffOn (muSide_contDiffOn_one_closed i side)).differentiableOn
      (by norm_num) (P.x0 t) hX0).hasDerivWithinAt
    exact (hd2.add (hdm.const_mul σ)).derivWithin (sideInterval_uniqueDiff hgeo side t _ hX0)
  have heq1 : derivWithin (fun y => sideDx P side (outer φm φp side) t y) (sideInterval P side t) (P.x0 t) = j := rfl
  have heq2 : derivWithin (derivWithin (fun y => sideDx P side (outer φm φp side) t y) (sideInterval P side t))
      (sideInterval P side t) (P.x0 t) = phi3 := rfl
  rw [show (fun s => (sideDx P side (outer φm φp side) t (P.x0 t + s * ξ) -
      taylorWithinEval (fun y => sideDx P side (outer φm φp side) t y) 2 (sideInterval P side t) (P.x0 t)
        (P.x0 t + s * ξ)) / s ^ 2) = (fun s => (sideDx P side (outer φm φp side) t (P.x0 t + s * ξ) -
      (h + s * (ξ * j) + s ^ 2 * ((1 / 2 : ℝ) * ξ ^ 2 * phi3))) / s ^ 2) from by
    funext s
    rw [taylor_two_eval, iteratedDerivWithin_one, iteratedDerivWithin_succ, iteratedDerivWithin_one, heq1, heq2]
    change (sideDx P side (outer φm φp side) t (P.x0 t + s * ξ) -
        (h + (P.x0 t + s * ξ - P.x0 t) * j + (P.x0 t + s * ξ - P.x0 t) ^ 2 / 2 * phi3)) / s ^ 2 = _
    ring] at hφ2
  simp only [pow_one] at h11
  rw [show (fun s => (sideDx P side (regular1 P φm φp E side) t (P.x0 t + s * ξ) -
      taylorWithinEval (fun y => sideDx P side (regular1 P φm φp E side) t y) 1 (sideInterval P side t) (P.x0 t)
        (P.x0 t + s * ξ)) / s) = (fun s => (sideDx P side (regular1 P φm φp E side) t (P.x0 t + s * ξ) -
      (z + s * (ξ * v1xx))) / s) from by
    funext s
    rw [taylor_one_eval, iteratedDerivWithin_one]
    simp only [z, v1xx, sideDx2]
    ring] at h11
  have hsum : Tendsto (fun s => (sideDx P side (outer φm φp side) t (P.x0 t + s * ξ) -
      (h + s * (ξ * j) + s ^ 2 * ((1 / 2 : ℝ) * ξ ^ 2 * phi3))) / s ^ 2 +
      (sideDx P side (regular1 P φm φp E side) t (P.x0 t + s * ξ) - (z + s * (ξ * v1xx))) / s +
      (sideDx P side (D0p.outer2 side) t (P.x0 t + s * ξ) - sideDx P side (D0p.outer2 side) t (P.x0 t)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (hφ2.add h11).add h20
  refine hsum.congr' ?_
  filter_upwards [hseg, eventually_ne_zero_gt] with s hs hsne
  have hc1 := centerBase_xi_full (D := D0p) (K := K) (s := s) (ξ := ξ) (t := t) (p := p₀ t)
    (r := (c4StagePack i4 fixed).r_com) i hO hzero hzero hξ hs hξK hKnh (by simpa using hrpos)
  have hfx : familyXi (layerDomain side) (outerBarrierBase P φm φp E D side σ s) ξ t p =
      familyXi (layerDomain side) (centerBase P φm φp E D0p side s) ξ t (p₀ t) := by
    simp only [familyXi]
    congr 1
    funext z
    simp only [outerBarrierBase, centerBase, regPoly, D0p, q1OuterPieces]
    ring
  rw [hfx]
  have hd0 : derivWithin (fun _ : ℝ => (0 : ℝ)) (layerDomain side) ξ = 0 :=
    (hasDerivWithinAt_const ξ (layerDomain side) (0 : ℝ)).derivWithin (layerDomain_uniqueDiff side hξ)
  rw [show familyXi (layerDomain side) (centerBase P φm φp E D0p side s) ξ t (p₀ t) =
      s * (sideDx P side (outer φm φp side) t (P.x0 t + s * ξ) +
        s * sideDx P side (regular1 P φm φp E side) t (P.x0 t + s * ξ) +
        s ^ 2 * sideDx P side (D0p.outer2 side) t (P.x0 t + s * ξ)) from by
    simp only [familyXi, D0p, q1OuterPieces, hd0, zero_add, add_zero, mul_zero] at hc1 ⊢
    exact hc1]
  rw [hvx_eq]
  field_simp
  ring
end Rev128SecondOrderBarrier
