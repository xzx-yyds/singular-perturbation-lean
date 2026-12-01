import SingularPerturbation.SecondOrder.Rev128SecQ2SourceTail

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.SideJets
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {side : Side}
def sideStrip (P : EquationData) (T : ℝ) (side : Side) : Set (ℝ × ℝ) :=
  {p | p ∈ sideDomain P side ∧ p.2 ∈ Icc (0 : ℝ) T}
theorem sideStrip_subset_domain (T : ℝ) (side : Side) :
    sideStrip P T side ⊆ sideDomain P side := fun _ h => h.1
theorem sideStrip_subset_rect (i : SecondBarrierInputsSimple P φm φp p₀ E) (T : ℝ) (side : Side) :
    sideStrip P T side ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) T := by
  cases side with
  | minus =>
      rintro ⟨x, t⟩ ⟨⟨h1, h2⟩, h3⟩
      have hi := i.toInputs.h.geometry.interface_inside t
      exact ⟨⟨h1, h2.trans hi.2.le⟩, h3⟩
  | plus =>
      rintro ⟨x, t⟩ ⟨⟨h1, h2⟩, h3⟩
      have hi := i.toInputs.h.geometry.interface_inside t
      exact ⟨⟨hi.1.le.trans h1, h2⟩, h3⟩
theorem isClosed_sideStrip (i : SecondBarrierInputsSimple P φm φp p₀ E) (T : ℝ) (side : Side) :
    IsClosed (sideStrip P T side) := by
  have hx : Continuous (fun p : ℝ × ℝ => P.x0 p.2) :=
    i.toInputs.hx.continuous.comp continuous_snd
  have h1 : IsClosed {p : ℝ × ℝ | -1 ≤ p.1} := isClosed_le continuous_const continuous_fst
  have h3 : IsClosed {p : ℝ × ℝ | p.2 ∈ Icc (0 : ℝ) T} :=
    isClosed_Icc.preimage continuous_snd
  cases side with
  | minus =>
      have h2 : IsClosed {p : ℝ × ℝ | p.1 ≤ P.x0 p.2} := isClosed_le continuous_fst hx
      have hEq : sideStrip P T Side.minus
          = {p : ℝ × ℝ | -1 ≤ p.1} ∩ ({p : ℝ × ℝ | p.1 ≤ P.x0 p.2} ∩ {p : ℝ × ℝ | p.2 ∈ Icc (0 : ℝ) T}) := by
        ext p
        simp only [sideStrip, sideDomain, leftClosed, mem_ofPred_eq, mem_inter_iff]
        tauto
      rw [hEq]
      exact h1.inter (h2.inter h3)
  | plus =>
      have h2 : IsClosed {p : ℝ × ℝ | P.x0 p.2 ≤ p.1} := isClosed_le hx continuous_fst
      have h4 : IsClosed {p : ℝ × ℝ | p.1 ≤ 1} := isClosed_le continuous_fst continuous_const
      have hEq : sideStrip P T Side.plus
          = {p : ℝ × ℝ | P.x0 p.2 ≤ p.1} ∩ ({p : ℝ × ℝ | p.1 ≤ 1} ∩ {p : ℝ × ℝ | p.2 ∈ Icc (0 : ℝ) T}) := by
        ext p
        simp only [sideStrip, sideDomain, rightClosed, mem_ofPred_eq, mem_inter_iff]
        tauto
      rw [hEq]
      exact h2.inter (h4.inter h3)
theorem isCompact_sideStrip (i : SecondBarrierInputsSimple P φm φp p₀ E) (T : ℝ) (side : Side) :
    IsCompact (sideStrip P T side) :=
  IsCompact.of_isClosed_subset (isCompact_Icc.prod isCompact_Icc) (isClosed_sideStrip i T side)
    (sideStrip_subset_rect i T side)
def boxStrip (P : EquationData) (E T : ℝ) (side : Side) : Set ((ℝ × ℝ × ℝ) × ℝ) :=
  box P.stateLo P.stateHi E (sideStrip P T side)
theorem boxStrip_subset_coefBox (T : ℝ) (side : Side) :
    boxStrip P E T side ⊆ coefBox P E side := by
  rintro ⟨⟨u, x, t⟩, e⟩ ⟨⟨hu, hx⟩, he⟩
  exact ⟨⟨hu, sideStrip_subset_domain T side hx⟩, he⟩
theorem isCompact_boxStrip (i : SecondBarrierInputsSimple P φm φp p₀ E) (T : ℝ) (side : Side) :
    IsCompact (boxStrip P E T side) :=
  (isCompact_Icc.prod (isCompact_sideStrip i T side)).prod isCompact_Icc
theorem boxStrip_nonempty (i : SecondBarrierInputsSimple P φm φp p₀ E) {T : ℝ} (hT : 0 ≤ T)
    (side : Side) : (boxStrip P E T side).Nonempty := by
  have hi := i.toInputs.h.geometry.interface_inside 0
  have he : (0 : ℝ) ∈ Icc (0 : ℝ) E := ⟨le_rfl, i.toInputs.hE.le⟩
  have hu : P.stateLo ∈ Icc P.stateLo P.stateHi := ⟨le_rfl, (stateLo_lt_stateHi i).le⟩
  cases side with
  | minus =>
      exact ⟨⟨(P.stateLo, -1, 0), 0⟩, ⟨⟨hu, ⟨⟨le_rfl, hi.1.le⟩, ⟨le_rfl, hT⟩⟩⟩, he⟩⟩
  | plus =>
      exact ⟨⟨(P.stateLo, 1, 0), 0⟩, ⟨⟨hu, ⟨⟨hi.2.le, le_rfl⟩, ⟨le_rfl, hT⟩⟩⟩, he⟩⟩
theorem uniqueDiffOn_coefBox (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    UniqueDiffOn ℝ (coefBox P E side) :=
  ((uniqueDiffOn_Icc (stateLo_lt_stateHi i)).prod (uniqueDiff_sideDomain i side)).prod
    (uniqueDiffOn_Icc i.toInputs.hE)
theorem exists_fderivWithin_bound {K : Set ((ℝ × ℝ × ℝ) × ℝ)} {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : ((ℝ × ℝ × ℝ) × ℝ) → F}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (hK : IsCompact K) (hne : K.Nonempty)
    (hsub : K ⊆ coefBox P E side) (hg : ContDiffOn ℝ 1 g (coefBox P E side)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q ∈ K, ‖fderivWithin ℝ g (coefBox P E side) q‖ ≤ M := by
  have hcont : ContinuousOn (fun q => ‖fderivWithin ℝ g (coefBox P E side) q‖) K :=
    ((hg.continuousOn_fderivWithin (uniqueDiffOn_coefBox i side) le_rfl).mono hsub).norm
  obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne hcont
  exact ⟨_, norm_nonneg _, fun q hq => hmax hq⟩
theorem dir1_bound {K : Set ((ℝ × ℝ × ℝ) × ℝ)} {g : ((ℝ × ℝ × ℝ) × ℝ) → ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (hK : IsCompact K) (hne : K.Nonempty)
    (hsub : K ⊆ coefBox P E side) (hg : ContDiffOn ℝ 1 g (coefBox P E side)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (v : (ℝ × ℝ × ℝ) × ℝ) (q : (ℝ × ℝ × ℝ) × ℝ), q ∈ K →
      |direction (coefBox P E side) g v q| ≤ M * ‖v‖ := by
  obtain ⟨M, hM, hb⟩ := exists_fderivWithin_bound (P := P) (E := E) (side := side) i hK hne hsub hg
  refine ⟨M, hM, fun v q hq => ?_⟩
  have h1 : |direction (coefBox P E side) g v q|
      = ‖fderivWithin ℝ g (coefBox P E side) q v‖ := rfl
  rw [h1]
  exact (ContinuousLinearMap.le_opNorm (fderivWithin ℝ g (coefBox P E side) q) v).trans
    (mul_le_mul_of_nonneg_right (hb q hq) (norm_nonneg v))
theorem fderivWithin_clm_apply {K : Set ((ℝ × ℝ × ℝ) × ℝ)}
    {L : ((ℝ × ℝ × ℝ) × ℝ) → (((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] ℝ)} {q : (ℝ × ℝ × ℝ) × ℝ}
    {v : (ℝ × ℝ × ℝ) × ℝ} (hL : DifferentiableWithinAt ℝ L K q)
    (hud : UniqueDiffWithinAt ℝ K q) :
    fderivWithin ℝ (fun q => L q v) K q
      = (ContinuousLinearMap.apply ℝ ℝ v).comp (fderivWithin ℝ L K q) := by
  have hcomp : HasFDerivWithinAt (fun q => (ContinuousLinearMap.apply ℝ ℝ v) (L q))
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderivWithin ℝ L K q)) K q :=
    ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt (x := L q)).comp_hasFDerivWithinAt q
      hL.hasFDerivWithinAt
  have hfun : (fun q => (ContinuousLinearMap.apply ℝ ℝ v) (L q)) = fun q => L q v := by
    funext q
    exact ContinuousLinearMap.apply_apply v (L q)
  rw [hfun] at hcomp
  exact hcomp.fderivWithin hud
theorem norm_fderivWithin_apply_le {K : Set ((ℝ × ℝ × ℝ) × ℝ)}
    {L : ((ℝ × ℝ × ℝ) × ℝ) → (((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] ℝ)} {q : (ℝ × ℝ × ℝ) × ℝ}
    {v : (ℝ × ℝ × ℝ) × ℝ} (hL : DifferentiableWithinAt ℝ L K q)
    (hud : UniqueDiffWithinAt ℝ K q) :
    ‖fderivWithin ℝ (fun q => L q v) K q‖ ≤ ‖fderivWithin ℝ L K q‖ * ‖v‖ := by
  rw [fderivWithin_clm_apply hL hud]
  have hA : ‖ContinuousLinearMap.apply ℝ ℝ v‖ ≤ ‖v‖ := by
    refine ContinuousLinearMap.opNorm_le_bound (ContinuousLinearMap.apply ℝ ℝ v) (norm_nonneg v)
      (fun f => ?_)
    rw [ContinuousLinearMap.apply_apply]
    exact (ContinuousLinearMap.le_opNorm f v).trans_eq (mul_comm _ _)
  calc ‖(ContinuousLinearMap.apply ℝ ℝ v).comp (fderivWithin ℝ L K q)‖
      ≤ ‖ContinuousLinearMap.apply ℝ ℝ v‖ * ‖fderivWithin ℝ L K q‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖v‖ * ‖fderivWithin ℝ L K q‖ :=
        mul_le_mul_of_nonneg_right hA (norm_nonneg (fderivWithin ℝ L K q))
    _ = ‖fderivWithin ℝ L K q‖ * ‖v‖ := mul_comm _ _
theorem dir2_bound {K : Set ((ℝ × ℝ × ℝ) × ℝ)} {g : ((ℝ × ℝ × ℝ) × ℝ) → ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (hK : IsCompact K) (hne : K.Nonempty)
    (hsub : K ⊆ coefBox P E side) (hg : ContDiffOn ℝ 2 g (coefBox P E side)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (v1 v2 q : (ℝ × ℝ × ℝ) × ℝ), q ∈ K →
      |direction (coefBox P E side) (direction (coefBox P E side) g v1) v2 q|
        ≤ M * ‖v1‖ * ‖v2‖ := by
  have huc := uniqueDiffOn_coefBox (P := P) (E := E) (side := side) i
  have hD1 : ContDiffOn ℝ 1 (fderivWithin ℝ g (coefBox P E side)) (coefBox P E side) :=
    hg.fderivWithin huc (by norm_num)
  obtain ⟨M, hM, hb⟩ :=
    exists_fderivWithin_bound (P := P) (E := E) (side := side)
      (F := ((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] ℝ) (g := fderivWithin ℝ g (coefBox P E side)) i hK hne hsub hD1
  refine ⟨M, hM, fun v1 v2 q hq => ?_⟩
  have hfun : direction (coefBox P E side) g v1
      = fun q => fderivWithin ℝ g (coefBox P E side) q v1 := rfl
  rw [hfun, direction]
  have hdiff : DifferentiableWithinAt ℝ (fderivWithin ℝ g (coefBox P E side)) (coefBox P E side) q :=
    hD1.differentiableOn one_ne_zero q (hsub hq)
  have hstep := norm_fderivWithin_apply_le (K := coefBox P E side)
    (L := fderivWithin ℝ g (coefBox P E side)) (q := q) (v := v1) hdiff (huc q (hsub hq))
  have h1 : |fderivWithin ℝ (fun q => fderivWithin ℝ g (coefBox P E side) q v1) (coefBox P E side) q v2|
      = ‖fderivWithin ℝ (fun q => fderivWithin ℝ g (coefBox P E side) q v1) (coefBox P E side) q v2‖ :=
    rfl
  rw [h1]
  calc ‖fderivWithin ℝ (fun q => fderivWithin ℝ g (coefBox P E side) q v1) (coefBox P E side) q v2‖
      ≤ ‖fderivWithin ℝ (fun q => fderivWithin ℝ g (coefBox P E side) q v1) (coefBox P E side) q‖ * ‖v2‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (M * ‖v1‖) * ‖v2‖ :=
        mul_le_mul_of_nonneg_right
          (hstep.trans (mul_le_mul_of_nonneg_right (hb q hq) (norm_nonneg v1))) (norm_nonneg v2)
    _ = M * ‖v1‖ * ‖v2‖ := by ring
theorem exists_atom_bound {K : Set ((ℝ × ℝ × ℝ) × ℝ)} {Ψ : ((ℝ × ℝ × ℝ) × ℝ) → ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (hK : IsCompact K) (hne : K.Nonempty)
    (hsub : K ⊆ coefBox P E side) (hΨ : ContDiffOn ℝ 2 Ψ (coefBox P E side)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ Q ∈ K, |Ψ Q| ≤ M ∧
      ‖fderivWithin ℝ Ψ (coefBox P E side) Q‖ ≤ M ∧
      ‖fderivWithin ℝ (fderivWithin ℝ Ψ (coefBox P E side)) (coefBox P E side) Q‖ ≤ M := by
  have huc := uniqueDiffOn_coefBox (P := P) (E := E) (side := side) i
  have hval : ContinuousOn (fun Q => |Ψ Q|) K := (hΨ.continuousOn.mono hsub).abs
  obtain ⟨Q₀, hQ₀, hmax⟩ := hK.exists_isMaxOn hne hval
  obtain ⟨M₁, hM₁, hb₁⟩ :=
    exists_fderivWithin_bound (P := P) (E := E) (side := side)
      (F := ℝ) (g := Ψ) i hK hne hsub (hΨ.of_le (m := 1) (by norm_num))
  obtain ⟨M₂, hM₂, hb₂⟩ :=
    exists_fderivWithin_bound (P := P) (E := E) (side := side)
      (F := ((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] ℝ)
      (g := fderivWithin ℝ Ψ (coefBox P E side)) i hK hne hsub
      (hΨ.fderivWithin huc (m := 1) (by norm_num))
  refine ⟨max |Ψ Q₀| (max M₁ M₂), le_trans (abs_nonneg _) (le_max_left _ _), fun Q hQ => ?_⟩
  refine ⟨(hmax hQ).trans (le_max_left _ _), ?_, ?_⟩
  · exact (hb₁ Q hQ).trans ((le_max_left M₁ M₂).trans (le_max_right _ _))
  · exact (hb₂ Q hQ).trans ((le_max_right M₁ M₂).trans (le_max_right _ _))
def uMove (Q : (ℝ × ℝ × ℝ) × ℝ) (d : ℝ) : (ℝ × ℝ × ℝ) × ℝ :=
  ((Q.1.1 + d, Q.1.2.1, Q.1.2.2), Q.2)
theorem uMove_zero (Q : (ℝ × ℝ × ℝ) × ℝ) : uMove Q 0 = Q := by
  obtain ⟨⟨u, x, t⟩, e⟩ := Q
  simp [uMove]
theorem norm_uMoveDir (d : ℝ) : ‖(((d, 0, 0), 0) : (ℝ × ℝ × ℝ) × ℝ)‖ = |d| := by
  simp [Prod.norm_def, abs_nonneg]
theorem uMove_hasDerivAt (Q : (ℝ × ℝ × ℝ) × ℝ) (d : ℝ) (s : ℝ) :
    HasDerivAt (fun σ : ℝ => uMove Q (σ * d)) (((d, 0, 0), 0) : (ℝ × ℝ × ℝ) × ℝ) s := by
  obtain ⟨⟨u, x, t⟩, e⟩ := Q
  have h1 : HasDerivAt (fun σ : ℝ => u + σ * d) d s := by
    simpa using ((hasDerivAt_id s).mul_const d).const_add u
  have h2 : HasDerivAt (fun σ : ℝ => ((u + σ * d, (x, t)), e)) (((d, (0, 0)), (0 : ℝ))) s :=
    (h1.prodMk ((hasDerivAt_const s x).prodMk (hasDerivAt_const s t))).prodMk
      (hasDerivAt_const s e)
  exact h2
theorem abs_u_sub_le {Ψ : ((ℝ × ℝ × ℝ) × ℝ) → ℝ} {M : ℝ}
    (hM : ∀ Q ∈ coefBox P E side, ‖fderivWithin ℝ Ψ (coefBox P E side) Q‖ ≤ M)
    (hΨ : ContDiffOn ℝ 1 Ψ (coefBox P E side))
    {Q : (ℝ × ℝ × ℝ) × ℝ} {d : ℝ}
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1, uMove Q (s * d) ∈ coefBox P E side) :
    |Ψ (uMove Q d) - Ψ Q| ≤ M * |d| := by
  have hpath : Continuous (fun s : ℝ => uMove Q (s * d)) := by
    obtain ⟨⟨u, x, t⟩, e⟩ := Q
    exact (((continuous_const.add (continuous_id.mul_const d)).prodMk
      (continuous_const.prodMk continuous_const)).prodMk continuous_const)
  have hcont : ContinuousOn (fun s : ℝ => Ψ (uMove Q (s * d))) (Icc (0 : ℝ) 1) :=
    hΨ.continuousOn.comp hpath.continuousOn hseg
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s : ℝ => Ψ (uMove Q (s * d)))
      (fderivWithin ℝ Ψ (coefBox P E side) (uMove Q (s * d)) (((d, 0, 0), 0) : (ℝ × ℝ × ℝ) × ℝ)) s := by
    intro s hs
    have hmem : uMove Q (s * d) ∈ coefBox P E side := hseg s ⟨hs.1.le, hs.2.le⟩
    have hwithin : HasFDerivWithinAt Ψ (fderivWithin ℝ Ψ (coefBox P E side) (uMove Q (s * d)))
        (coefBox P E side) (uMove Q (s * d)) :=
      (hΨ.differentiableOn one_ne_zero _ hmem).hasFDerivWithinAt
    have hev : ∀ᶠ σ : ℝ in 𝓝 s, uMove Q (σ * d) ∈ coefBox P E side := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with σ hσ
      exact hseg σ ⟨hσ.1.le, hσ.2.le⟩
    exact hwithin.comp_hasDerivAt s (uMove_hasDerivAt Q d s) hev
  have hbound : ∀ s ∈ Ioo (0 : ℝ) 1,
      |fderivWithin ℝ Ψ (coefBox P E side) (uMove Q (s * d)) (((d, 0, 0), 0) : (ℝ × ℝ × ℝ) × ℝ)|
        ≤ M * |d| := by
    intro s hs
    have hmem : uMove Q (s * d) ∈ coefBox P E side := hseg s ⟨hs.1.le, hs.2.le⟩
    have h1 : ‖fderivWithin ℝ Ψ (coefBox P E side) (uMove Q (s * d)) (((d, 0, 0), 0))‖
        ≤ ‖fderivWithin ℝ Ψ (coefBox P E side) (uMove Q (s * d))‖ * ‖(((d, 0, 0), 0) : (ℝ × ℝ × ℝ) × ℝ)‖ :=
      ContinuousLinearMap.le_opNorm _ _
    rw [norm_uMoveDir] at h1
    calc |fderivWithin ℝ Ψ (coefBox P E side) (uMove Q (s * d)) (((d, 0, 0), 0) : (ℝ × ℝ × ℝ) × ℝ)|
        = ‖fderivWithin ℝ Ψ (coefBox P E side) (uMove Q (s * d)) (((d, 0, 0), 0))‖ := rfl
      _ ≤ ‖fderivWithin ℝ Ψ (coefBox P E side) (uMove Q (s * d))‖ * |d| := h1
      _ ≤ M * |d| := mul_le_mul_of_nonneg_right (hM _ hmem) (abs_nonneg d)
  have h := abs_sub_le_of_abs_deriv_le (f := fun s : ℝ => Ψ (uMove Q (s * d)))
    (f' := fun s => fderivWithin ℝ Ψ (coefBox P E side) (uMove Q (s * d)) (((d, 0, 0), 0)))
    one_pos hcont hderiv hbound
  simp only [one_mul, zero_mul] at h
  rw [uMove_zero] at h
  simpa using h
theorem periodic_bound_extension {f : ℝ → ℝ} {T M : ℝ} (hT : 0 < T)
    (hper : ∀ t, f (t + T) = f t) (hM : ∀ t ∈ Icc (0 : ℝ) T, |f t| ≤ M) :
    ∀ t, |f t| ≤ M := by
  intro t
  have hmem : t - toIcoDiv (p := T) hT 0 t • T ∈ Ico (0 : ℝ) T := by
    simpa using sub_toIcoDiv_zsmul_mem_Ico (p := T) hT 0 t
  set n : ℤ := toIcoDiv (p := T) hT 0 t with hn
  have hmemn : t - n • T ∈ Ico (0 : ℝ) T := by rw [hn]; exact hmem
  have hper' : Function.Periodic f T := fun x => hper x
  have hstep : f (t - n • T + ↑n * T) = f (t - n • T) := hper'.int_mul n (t - n • T)
  have harg : t - n • T + ↑n * T = t := by
    rw [zsmul_eq_mul]; ring
  rw [harg] at hstep
  rw [hstep]
  exact hM _ ⟨hmemn.1, hmemn.2.le⟩
end Rev128SecondOrderBarrier
