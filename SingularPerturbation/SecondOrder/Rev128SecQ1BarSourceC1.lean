import SingularPerturbation.SecondOrder.Rev128SecQ1BarOuterTraces

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
open Set Filter MeasureTheory
open scoped Topology ContDiff
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularSideSolver DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.SideJets ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {side : Side}
theorem sideA_contDiffOn_four (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 4 (full (sideA P side)) (coefBox P E side) := by
  cases side with
  | minus => exact i4.hAm4
  | plus => exact i4.hAp4
theorem sideF_contDiffOn_four (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 4 (full (sideF P side)) (coefBox P E side) := by
  cases side with
  | minus => exact i4.hfm4
  | plus => exact i4.hfp4
noncomputable def psiDir4 (P : EquationData) (E : ℝ) (side : Side)
    (G : ((ℝ × ℝ × ℝ) × ℝ) → ℝ) (v : (ℝ × ℝ) × ℝ) : ((ℝ × ℝ × ℝ) × ℝ) → ℝ :=
  direction (coefBox P E side) G (sliceLin v)
theorem psiDir4_cd {n : ℕ} (i : SecondBarrierInputsSimple P φm φp p₀ E)
    {G : ((ℝ × ℝ × ℝ) × ℝ) → ℝ} (hG : ContDiffOn ℝ (n + 1 : ℕ) G (coefBox P E side))
    (v : (ℝ × ℝ) × ℝ) :
    ContDiffOn ℝ n (psiDir4 P E side G v) (coefBox P E side) :=
  direction_smooth (uniqueDiffOn_coefBox i side) hG (sliceLin v)
private theorem psiDir4_cd1 (i : SecondBarrierInputsSimple P φm φp p₀ E)
    {G : ((ℝ × ℝ × ℝ) × ℝ) → ℝ} (hG : ContDiffOn ℝ 2 G (coefBox P E side))
    (v : (ℝ × ℝ) × ℝ) :
    ContDiffOn ℝ 1 (psiDir4 P E side G v) (coefBox P E side) :=
  psiDir4_cd (n := 1) i hG v
private theorem psiDir4_cd2 (i : SecondBarrierInputsSimple P φm φp p₀ E)
    {G : ((ℝ × ℝ × ℝ) × ℝ) → ℝ} (hG : ContDiffOn ℝ 3 G (coefBox P E side))
    (v : (ℝ × ℝ) × ℝ) :
    ContDiffOn ℝ 2 (psiDir4 P E side G v) (coefBox P E side) :=
  psiDir4_cd (n := 2) i hG v
theorem psiDir4_shift (i : SecondBarrierInputsSimple P φm φp p₀ E)
    {G : ((ℝ × ℝ × ℝ) × ℝ) → ℝ}
    (hG : ∀ (m : ℤ) p, p ∈ coefBox P E side → G (p + m • boxShift P.T) = G p)
    (v : (ℝ × ℝ) × ℝ) (m : ℤ) :
    ∀ p ∈ coefBox P E side,
      psiDir4 P E side G v (p + m • boxShift P.T) = psiDir4 P E side G v p :=
  direction_add_zsmul i hG (sliceLin v) m
theorem dir_boxT_eq_psiDir4 {t : ℝ} {q : (ℝ × ℝ) × ℝ} {v : (ℝ × ℝ) × ℝ}
    {F3 : ((ℝ × ℝ) × ℝ) → ℝ} {G4 : ((ℝ × ℝ × ℝ) × ℝ) → ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hq : q ∈ boxT P E side t)
    (hG : ContDiffOn ℝ 1 G4 (coefBox P E side))
    (heq : ∀ r ∈ boxT P E side t, F3 r = G4 (sliceL t r)) :
    direction (boxT P E side t) F3 v q = psiDir4 P E side G4 v (sliceL t q) := by
  have hud := (uniqueDiff_boxT i side t).uniqueDiffWithinAt hq
  have hmem := sliceL_mapsTo (P := P) (E := E) (side := side) t hq
  have hdiff : DifferentiableWithinAt ℝ G4 (coefBox P E side) (sliceL t q) :=
    (hG.differentiableOn (by norm_num)) _ hmem
  have h1 := direction_slice (P := P) (E := E) (side := side) (G := G4) (t := t) (v := v)
    hud hdiff (sliceL_mapsTo (P := P) (E := E) (side := side) t)
  have hclm := fderivWithin_congr' (𝕜 := ℝ) (s := boxT P E side t)
    (f₁ := F3) (f := fun r => G4 (sliceL t r)) heq hq
  have hval := congrArg (fun L : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ => L v) hclm
  simpa only [direction, psiDir4] using hval.trans h1
noncomputable def psi2Dir4 (P : EquationData) (E : ℝ) (side : Side)
    (G : ((ℝ × ℝ × ℝ) × ℝ) → ℝ) (v₁ v₂ : (ℝ × ℝ) × ℝ) : ((ℝ × ℝ × ℝ) × ℝ) → ℝ :=
  psiDir4 P E side (psiDir4 P E side G v₁) v₂
noncomputable def psi3Dir4 (P : EquationData) (E : ℝ) (side : Side)
    (G : ((ℝ × ℝ × ℝ) × ℝ) → ℝ) (v₁ v₂ v₃ : (ℝ × ℝ) × ℝ) : ((ℝ × ℝ × ℝ) × ℝ) → ℝ :=
  psiDir4 P E side (psi2Dir4 P E side G v₁ v₂) v₃
theorem psi2Dir4_cd2 (i : SecondBarrierInputsSimple P φm φp p₀ E)
    {G : ((ℝ × ℝ × ℝ) × ℝ) → ℝ} (hG : ContDiffOn ℝ 4 G (coefBox P E side))
    (v₁ v₂ : (ℝ × ℝ) × ℝ) :
    ContDiffOn ℝ 2 (psi2Dir4 P E side G v₁ v₂) (coefBox P E side) :=
  psiDir4_cd2 i (psiDir4_cd (n := 3) i hG v₁) v₂
theorem psi3Dir4_cd (i : SecondBarrierInputsSimple P φm φp p₀ E)
    {G : ((ℝ × ℝ × ℝ) × ℝ) → ℝ} (hG : ContDiffOn ℝ 4 G (coefBox P E side))
    (v₁ v₂ v₃ : (ℝ × ℝ) × ℝ) :
    ContDiffOn ℝ 1 (psi3Dir4 P E side G v₁ v₂ v₃) (coefBox P E side) :=
  psiDir4_cd1 i (psi2Dir4_cd2 i hG v₁ v₂) v₃
theorem psi2Dir4_shift (i : SecondBarrierInputsSimple P φm φp p₀ E)
    {G : ((ℝ × ℝ × ℝ) × ℝ) → ℝ}
    (hG : ∀ (m : ℤ) p, p ∈ coefBox P E side → G (p + m • boxShift P.T) = G p)
    (v₁ v₂ : (ℝ × ℝ) × ℝ) (m : ℤ) :
    ∀ p ∈ coefBox P E side,
      psi2Dir4 P E side G v₁ v₂ (p + m • boxShift P.T) = psi2Dir4 P E side G v₁ v₂ p :=
  psiDir4_shift i (psiDir4_shift i hG v₁) v₂ m
theorem psi3Dir4_shift (i : SecondBarrierInputsSimple P φm φp p₀ E)
    {G : ((ℝ × ℝ × ℝ) × ℝ) → ℝ}
    (hG : ∀ (m : ℤ) p, p ∈ coefBox P E side → G (p + m • boxShift P.T) = G p)
    (v₁ v₂ v₃ : (ℝ × ℝ) × ℝ) (m : ℤ) :
    ∀ p ∈ coefBox P E side,
      psi3Dir4 P E side G v₁ v₂ v₃ (p + m • boxShift P.T) =
        psi3Dir4 P E side G v₁ v₂ v₃ p :=
  psiDir4_shift i (psi2Dir4_shift i hG v₁ v₂) v₃ m
theorem dir2_boxT_eq_psi2Dir4 {t : ℝ} {q : (ℝ × ℝ) × ℝ} {v₁ v₂ : (ℝ × ℝ) × ℝ}
    {F3 : ((ℝ × ℝ) × ℝ) → ℝ} {G4 : ((ℝ × ℝ × ℝ) × ℝ) → ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hq : q ∈ boxT P E side t)
    (hG2 : ContDiffOn ℝ 2 G4 (coefBox P E side))
    (heq : ∀ r ∈ boxT P E side t, F3 r = G4 (sliceL t r)) :
    direction (boxT P E side t) (direction (boxT P E side t) F3 v₁) v₂ q =
      psi2Dir4 P E side G4 v₁ v₂ (sliceL t q) :=
  dir_boxT_eq_psiDir4 i hq (psiDir4_cd1 i hG2 v₁) (fun r hr =>
    dir_boxT_eq_psiDir4 i hr (hG2.of_le (by norm_num)) heq)
theorem dir3_boxT_eq_psi3Dir4 {t : ℝ} {q : (ℝ × ℝ) × ℝ} {v₁ v₂ v₃ : (ℝ × ℝ) × ℝ}
    {F3 : ((ℝ × ℝ) × ℝ) → ℝ} {G4 : ((ℝ × ℝ × ℝ) × ℝ) → ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hq : q ∈ boxT P E side t)
    (hG3 : ContDiffOn ℝ 3 G4 (coefBox P E side))
    (heq : ∀ r ∈ boxT P E side t, F3 r = G4 (sliceL t r)) :
    direction (boxT P E side t)
        (direction (boxT P E side t) (direction (boxT P E side t) F3 v₁) v₂) v₃ q =
      psi3Dir4 P E side G4 v₁ v₂ v₃ (sliceL t q) :=
  dir_boxT_eq_psiDir4 i hq (psiDir4_cd1 i (psiDir4_cd2 i hG3 v₁) v₂) (fun r hr =>
    dir2_boxT_eq_psi2Dir4 i hr (hG3.of_le (by norm_num)) heq)
noncomputable def pathSecond4 (P : EquationData) (E : ℝ) (side : Side)
    (G4 : ((ℝ × ℝ × ℝ) × ℝ) → ℝ) (q : (ℝ × ℝ × ℝ) × ℝ) (ξ B M : ℝ) : ℝ :=
  let u1 := psiDir4 P E side G4 ((1, 0), 0) q
  let uu := psi2Dir4 P E side G4 ((1, 0), 0) ((1, 0), 0) q
  let xu := psi2Dir4 P E side G4 ((1, 0), 0) ((0, 1), 0) q
  let eu := psi2Dir4 P E side G4 ((1, 0), 0) ((0, 0), 1) q
  let ux := psi2Dir4 P E side G4 ((0, 1), 0) ((1, 0), 0) q
  let xx := psi2Dir4 P E side G4 ((0, 1), 0) ((0, 1), 0) q
  let ex := psi2Dir4 P E side G4 ((0, 1), 0) ((0, 0), 1) q
  let ue := psi2Dir4 P E side G4 ((0, 0), 1) ((1, 0), 0) q
  let xe := psi2Dir4 P E side G4 ((0, 0), 1) ((0, 1), 0) q
  let ee := psi2Dir4 P E side G4 ((0, 0), 1) ((0, 0), 1) q
  ((uu * B + xu * ξ + eu) * B + u1 * (2 * M) +
    (ux * B + xx * ξ + ex) * ξ + (ue * B + xe * ξ + ee)) / 2
noncomputable def pathThird4 (P : EquationData) (E : ℝ) (side : Side)
    (G4 : ((ℝ × ℝ × ℝ) × ℝ) → ℝ) (q : (ℝ × ℝ × ℝ) × ℝ) (ξ B M N : ℝ) : ℝ :=
  let d1 (v : (ℝ × ℝ) × ℝ) := psiDir4 P E side G4 v q
  let d2 (v₁ v₂ : (ℝ × ℝ) × ℝ) := psi2Dir4 P E side G4 v₁ v₂ q
  let d3 (v₁ v₂ v₃ : (ℝ × ℝ) × ℝ) := psi3Dir4 P E side G4 v₁ v₂ v₃ q
  let dDiff2 (v₁ v₂ : (ℝ × ℝ) × ℝ) :=
    d3 v₁ v₂ ((1, 0), 0) * B + d3 v₁ v₂ ((0, 1), 0) * ξ + d3 v₁ v₂ ((0, 0), 1)
  let eU : (ℝ × ℝ) × ℝ := ((1, 0), 0)
  let eX : (ℝ × ℝ) × ℝ := ((0, 1), 0)
  let eE : (ℝ × ℝ) × ℝ := ((0, 0), 1)
  let dU := d2 eU eU * B + d2 eU eX * ξ + d2 eU eE
  ((((dDiff2 eU eU * B + d2 eU eU * (2 * M)) + (dDiff2 eU eX * ξ + d2 eU eX * 0) +
      dDiff2 eU eE) * B + 2 * dU * (2 * M) + d1 eU * (6 * N)) +
    ((dDiff2 eX eU * B + d2 eX eU * (2 * M)) + (dDiff2 eX eX * ξ + d2 eX eX * 0) +
      dDiff2 eX eE) * ξ +
    ((dDiff2 eE eU * B + d2 eE eU * (2 * M)) + (dDiff2 eE eX * ξ + d2 eE eX * 0) +
      dDiff2 eE eE)) / 6
theorem pathSecond_boxT_eq_pathSecond4 {t : ℝ} {q : (ℝ × ℝ) × ℝ}
    {F3 : ((ℝ × ℝ) × ℝ) → ℝ} {G4 : ((ℝ × ℝ × ℝ) × ℝ) → ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hq : q ∈ boxT P E side t)
    (hG2 : ContDiffOn ℝ 2 G4 (coefBox P E side))
    (heq : ∀ r ∈ boxT P E side t, F3 r = G4 (sliceL t r))
    (ξ B M : ℝ) :
    pathSecond (boxT P E side t) F3 q ξ B M =
      pathSecond4 P E side G4 (sliceL t q) ξ B M := by
  simp only [pathSecond, pathSecond4, pathJet2, pathDiff, jetAlong, Pi.add_apply, Pi.mul_apply]
  rw [dir_boxT_eq_psiDir4 i hq (hG2.of_le (by norm_num)) heq]
  have h2 (v₁ v₂ : (ℝ × ℝ) × ℝ) :=
    dir2_boxT_eq_psi2Dir4 (P := P) (E := E) (side := side) i hq hG2 heq (v₁ := v₁) (v₂ := v₂)
  simp only [h2]
  ring
theorem pathThird_boxT_eq_pathThird4 {t : ℝ} {q : (ℝ × ℝ) × ℝ}
    {F3 : ((ℝ × ℝ) × ℝ) → ℝ} {G4 : ((ℝ × ℝ × ℝ) × ℝ) → ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hq : q ∈ boxT P E side t)
    (hG3 : ContDiffOn ℝ 3 G4 (coefBox P E side))
    (heq : ∀ r ∈ boxT P E side t, F3 r = G4 (sliceL t r))
    (ξ B M N : ℝ) :
    pathThird (boxT P E side t) F3 q ξ B M N =
      pathThird4 P E side G4 (sliceL t q) ξ B M N := by
  simp only [pathThird, pathThird4, pathJet3, pathDiff, jetAlong, smul_eq_mul,
    Pi.add_apply, Pi.mul_apply, Pi.smul_apply]
  rw [dir_boxT_eq_psiDir4 i hq (hG3.of_le (by norm_num)) heq]
  have h2 (v₁ v₂ : (ℝ × ℝ) × ℝ) :=
    dir2_boxT_eq_psi2Dir4 (P := P) (E := E) (side := side) i hq (hG3.of_le (by norm_num)) heq
      (v₁ := v₁) (v₂ := v₂)
  have h3 (v₁ v₂ v₃ : (ℝ × ℝ) × ℝ) :=
    dir3_boxT_eq_psi3Dir4 (P := P) (E := E) (side := side) i hq hG3 heq
      (v₁ := v₁) (v₂ := v₂) (v₃ := v₃)
  simp only [h2, h3]
  ring
theorem contDiffOn_psiDir4_base4 {D : Pieces} {r : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    {G4 : ((ℝ × ℝ × ℝ) × ℝ) → ℝ} (hG : ContDiffOn ℝ 2 G4 (coefBox P E side))
    (hQ0 : ∀ s, D.Q0 s = Q0cand P φm φp s)
    (hQ0c : FamilyClass (layerDomain side) p₀ r (D.Q0 side))
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t)
    (v : (ℝ × ℝ) × ℝ) :
    ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) => psiDir4 P E side G4 v (base4 P φm φp D side z))
      (parDom (layerDomain side) p₀ r) :=
  (psiDir4_cd1 i hG v).comp
    (base4_contDiffOn_one i hQ0c)
    (fun _ hz => base4_mem i hQ0 hz.1 hz.2 htube)
theorem contDiffOn_psiDir4_trace4
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    {G4 : ((ℝ × ℝ × ℝ) × ℝ) → ℝ} (hG : ContDiffOn ℝ 2 G4 (coefBox P E side))
    (v : (ℝ × ℝ) × ℝ) {r : ℝ} :
    ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) =>
        psiDir4 P E side G4 v (traceBoxCurve P (outer φm φp side) z.2.1))
      (parDom (layerDomain side) p₀ r) := by
  have ht : ContDiff ℝ 1 (fun t : ℝ =>
      psiDir4 P E side G4 v (traceBoxCurve P (outer φm φp side) t)) :=
    (psiDir4_cd1 i hG v).comp_contDiff
      ((traceBoxCurve_contDiff i side).of_le (by norm_num))
      (fun t => traceBoxCurve_mem_coefBox i t)
  exact contDiffOn_tlift ht
theorem contDiffOn_pathSecond4_base4 {D : Pieces} {r : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    {G4 : ((ℝ × ℝ × ℝ) × ℝ) → ℝ} (hG3 : ContDiffOn ℝ 3 G4 (coefBox P E side))
    (hQ0 : ∀ s, D.Q0 s = Q0cand P φm φp s)
    (hQ0c : FamilyClass (layerDomain side) p₀ r (D.Q0 side))
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t)
    {B M : ℝ × (ℝ × ℝ) → ℝ}
    (hB : ContDiffOn ℝ 1 B (parDom (layerDomain side) p₀ r))
    (hM : ContDiffOn ℝ 1 M (parDom (layerDomain side) p₀ r)) :
    ContDiffOn ℝ 1 (fun z => pathSecond4 P E side G4 (base4 P φm φp D side z) z.1 (B z) (M z))
      (parDom (layerDomain side) p₀ r) := by
  have hd1 := contDiffOn_psiDir4_base4 i (hG3.of_le (by norm_num)) hQ0 hQ0c htube ((1, 0), 0)
  have hd2 (v₁ v₂ : (ℝ × ℝ) × ℝ) : ContDiffOn ℝ 1
      (fun z => psi2Dir4 P E side G4 v₁ v₂ (base4 P φm φp D side z))
      (parDom (layerDomain side) p₀ r) :=
    contDiffOn_psiDir4_base4 i (psiDir4_cd2 i hG3 v₁) hQ0 hQ0c htube v₂
  have huu := hd2 ((1, 0), 0) ((1, 0), 0); have hxu := hd2 ((1, 0), 0) ((0, 1), 0)
  have heu := hd2 ((1, 0), 0) ((0, 0), 1); have hux := hd2 ((0, 1), 0) ((1, 0), 0)
  have hxx := hd2 ((0, 1), 0) ((0, 1), 0); have hex := hd2 ((0, 1), 0) ((0, 0), 1)
  have hue := hd2 ((0, 0), 1) ((1, 0), 0); have hxe := hd2 ((0, 0), 1) ((0, 1), 0)
  have hee := hd2 ((0, 0), 1) ((0, 0), 1)
  have hxi : ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) => z.1) (parDom (layerDomain side) p₀ r) :=
    contDiffOn_fst
  simp only [pathSecond4]
  exact (((((huu.mul hB).add (hxu.mul hxi)).add heu).mul hB).add
      (hd1.mul (contDiffOn_const.mul hM)) |>.add
    (((hux.mul hB).add (hxx.mul hxi)).add hex |>.mul hxi) |>.add
    (((hue.mul hB).add (hxe.mul hxi)).add hee)).div_const 2
theorem contDiffOn_pathSecond4_trace4
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    {G4 : ((ℝ × ℝ × ℝ) × ℝ) → ℝ} (hG3 : ContDiffOn ℝ 3 G4 (coefBox P E side))
    {r : ℝ} {B M : ℝ × (ℝ × ℝ) → ℝ}
    (hB : ContDiffOn ℝ 1 B (parDom (layerDomain side) p₀ r))
    (hM : ContDiffOn ℝ 1 M (parDom (layerDomain side) p₀ r)) :
    ContDiffOn ℝ 1 (fun z =>
        pathSecond4 P E side G4 (traceBoxCurve P (outer φm φp side) z.2.1) z.1 (B z) (M z))
      (parDom (layerDomain side) p₀ r) := by
  have hd1 := contDiffOn_psiDir4_trace4 i (hG3.of_le (by norm_num)) ((1, 0), 0) (r := r)
  have hd2 (v₁ v₂ : (ℝ × ℝ) × ℝ) : ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) =>
      psi2Dir4 P E side G4 v₁ v₂ (traceBoxCurve P (outer φm φp side) z.2.1))
      (parDom (layerDomain side) p₀ r) :=
    contDiffOn_psiDir4_trace4 i (psiDir4_cd2 i hG3 v₁) v₂
  have huu := hd2 ((1, 0), 0) ((1, 0), 0); have hxu := hd2 ((1, 0), 0) ((0, 1), 0)
  have heu := hd2 ((1, 0), 0) ((0, 0), 1); have hux := hd2 ((0, 1), 0) ((1, 0), 0)
  have hxx := hd2 ((0, 1), 0) ((0, 1), 0); have hex := hd2 ((0, 1), 0) ((0, 0), 1)
  have hue := hd2 ((0, 0), 1) ((1, 0), 0); have hxe := hd2 ((0, 0), 1) ((0, 1), 0)
  have hee := hd2 ((0, 0), 1) ((0, 0), 1)
  have hxi : ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) => z.1) (parDom (layerDomain side) p₀ r) :=
    contDiffOn_fst
  simp only [pathSecond4]
  exact (((((huu.mul hB).add (hxu.mul hxi)).add heu).mul hB).add
      (hd1.mul (contDiffOn_const.mul hM)) |>.add
    (((hux.mul hB).add (hxx.mul hxi)).add hex |>.mul hxi) |>.add
    (((hue.mul hB).add (hxe.mul hxi)).add hee)).div_const 2
theorem contDiffOn_pathThird4_base4 {D : Pieces} {r : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    {G4 : ((ℝ × ℝ × ℝ) × ℝ) → ℝ} (hG4 : ContDiffOn ℝ 4 G4 (coefBox P E side))
    (hQ0 : ∀ s, D.Q0 s = Q0cand P φm φp s)
    (hQ0c : FamilyClass (layerDomain side) p₀ r (D.Q0 side))
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t)
    {B M N : ℝ × (ℝ × ℝ) → ℝ}
    (hB : ContDiffOn ℝ 1 B (parDom (layerDomain side) p₀ r))
    (hM : ContDiffOn ℝ 1 M (parDom (layerDomain side) p₀ r))
    (hN : ContDiffOn ℝ 1 N (parDom (layerDomain side) p₀ r)) :
    ContDiffOn ℝ 1 (fun z =>
        pathThird4 P E side G4 (base4 P φm φp D side z) z.1 (B z) (M z) (N z))
      (parDom (layerDomain side) p₀ r) := by
  have hd1 := contDiffOn_psiDir4_base4 i (hG4.of_le (by norm_num)) hQ0 hQ0c htube ((1, 0), 0)
  have hd2 (v₁ v₂ : (ℝ × ℝ) × ℝ) : ContDiffOn ℝ 1
      (fun z => psi2Dir4 P E side G4 v₁ v₂ (base4 P φm φp D side z))
      (parDom (layerDomain side) p₀ r) :=
    contDiffOn_psiDir4_base4 i (psiDir4_cd2 i (hG4.of_le (by norm_num)) v₁) hQ0 hQ0c htube v₂
  have hd3 (v₁ v₂ v₃ : (ℝ × ℝ) × ℝ) : ContDiffOn ℝ 1
      (fun z => psi3Dir4 P E side G4 v₁ v₂ v₃ (base4 P φm φp D side z))
      (parDom (layerDomain side) p₀ r) :=
    contDiffOn_psiDir4_base4 i (psi2Dir4_cd2 i hG4 v₁ v₂) hQ0 hQ0c htube v₃
  have hxi : ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) => z.1) (parDom (layerDomain side) p₀ r) :=
    contDiffOn_fst
  have hdDiff2 (v₁ v₂ : (ℝ × ℝ) × ℝ) : ContDiffOn ℝ 1
      (fun z => psi3Dir4 P E side G4 v₁ v₂ ((1, 0), 0) (base4 P φm φp D side z) * B z +
        psi3Dir4 P E side G4 v₁ v₂ ((0, 1), 0) (base4 P φm φp D side z) * z.1 +
        psi3Dir4 P E side G4 v₁ v₂ ((0, 0), 1) (base4 P φm φp D side z))
      (parDom (layerDomain side) p₀ r) :=
    ((hd3 v₁ v₂ ((1, 0), 0)).mul hB |>.add ((hd3 v₁ v₂ ((0, 1), 0)).mul hxi)).add
      (hd3 v₁ v₂ ((0, 0), 1))
  have hdU : ContDiffOn ℝ 1
      (fun z => psi2Dir4 P E side G4 ((1, 0), 0) ((1, 0), 0) (base4 P φm φp D side z) * B z +
        psi2Dir4 P E side G4 ((1, 0), 0) ((0, 1), 0) (base4 P φm φp D side z) * z.1 +
        psi2Dir4 P E side G4 ((1, 0), 0) ((0, 0), 1) (base4 P φm φp D side z))
      (parDom (layerDomain side) p₀ r) :=
    ((hd2 ((1, 0), 0) ((1, 0), 0)).mul hB |>.add
      ((hd2 ((1, 0), 0) ((0, 1), 0)).mul hxi)).add (hd2 ((1, 0), 0) ((0, 0), 1))
  have hblk (v₁ : (ℝ × ℝ) × ℝ) : ContDiffOn ℝ 1
      (fun z => (psi3Dir4 P E side G4 v₁ ((1, 0), 0) ((1, 0), 0) (base4 P φm φp D side z) * B z +
          psi3Dir4 P E side G4 v₁ ((1, 0), 0) ((0, 1), 0) (base4 P φm φp D side z) * z.1 +
          psi3Dir4 P E side G4 v₁ ((1, 0), 0) ((0, 0), 1) (base4 P φm φp D side z)) * B z +
          psi2Dir4 P E side G4 v₁ ((1, 0), 0) (base4 P φm φp D side z) * (2 * M z) +
        ((psi3Dir4 P E side G4 v₁ ((0, 1), 0) ((1, 0), 0) (base4 P φm φp D side z) * B z +
          psi3Dir4 P E side G4 v₁ ((0, 1), 0) ((0, 1), 0) (base4 P φm φp D side z) * z.1 +
          psi3Dir4 P E side G4 v₁ ((0, 1), 0) ((0, 0), 1) (base4 P φm φp D side z)) * z.1 +
          psi2Dir4 P E side G4 v₁ ((0, 1), 0) (base4 P φm φp D side z) * 0) +
        (psi3Dir4 P E side G4 v₁ ((0, 0), 1) ((1, 0), 0) (base4 P φm φp D side z) * B z +
          psi3Dir4 P E side G4 v₁ ((0, 0), 1) ((0, 1), 0) (base4 P φm φp D side z) * z.1 +
          psi3Dir4 P E side G4 v₁ ((0, 0), 1) ((0, 0), 1) (base4 P φm φp D side z)))
      (parDom (layerDomain side) p₀ r) :=
    (((hdDiff2 v₁ ((1, 0), 0)).mul hB |>.add ((hd2 v₁ ((1, 0), 0)).mul (contDiffOn_const.mul hM))).add
      ((hdDiff2 v₁ ((0, 1), 0)).mul hxi |>.add ((hd2 v₁ ((0, 1), 0)).mul contDiffOn_const))).add
      (hdDiff2 v₁ ((0, 0), 1))
  simp only [pathThird4]
  exact ((((hblk ((1, 0), 0)).mul hB |>.add (contDiffOn_const.mul hdU |>.mul
      (contDiffOn_const.mul hM))).add (hd1.mul (contDiffOn_const.mul hN))).add
    ((hblk ((0, 1), 0)).mul hxi)).add (hblk ((0, 0), 1)) |>.div_const 6
noncomputable def muf (P : EquationData) (D : Pieces) (side : Side) : ℝ × (ℝ × ℝ) → ℝ :=
  fun z => D.mu side (P.x0 z.2.1) z.2.1
noncomputable def phi3f (P : EquationData) (φm φp : Field) (side : Side) : ℝ × (ℝ × ℝ) → ℝ :=
  fun z => phi3Trace P φm φp side z.2.1
noncomputable def v1xxf (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side) :
    ℝ × (ℝ × ℝ) → ℝ :=
  fun z => v1xxTrace P φm φp E side z.2.1
noncomputable def v2xf (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side) :
    ℝ × (ℝ × ℝ) → ℝ :=
  fun z => v2xTrace P φm φp E side z.2.1
noncomputable def muxf (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side) :
    ℝ × (ℝ × ℝ) → ℝ :=
  fun z => muxTrace P φm φp E side z.2.1
noncomputable def p1df (P : EquationData) (φm φp Qm Qp : Field) (E : ℝ) : ℝ × (ℝ × ℝ) → ℝ :=
  fun z => p1DerivTrace P φm φp Qm Qp E z.2.1
noncomputable def Q1tf (D : Pieces) (side : Side) : ℝ × (ℝ × ℝ) → ℝ :=
  fun z => familyT (D.Q1 side) z.1 z.2.1 z.2.2
noncomputable def Q1pf (D : Pieces) (side : Side) : ℝ × (ℝ × ℝ) → ℝ :=
  fun z => familyP (D.Q1 side) z.1 z.2.1 z.2.2
noncomputable def Q2f (D : Pieces) (side : Side) : ℝ × (ℝ × ℝ) → ℝ :=
  fun z => D.Q2 side z.1 z.2.1 z.2.2
noncomputable def Q2xif (D : Pieces) (side : Side) : ℝ × (ℝ × ℝ) → ℝ :=
  fun z => familyXi (layerDomain side) (D.Q2 side) z.1 z.2.1 z.2.2
noncomputable def q0f (D : Pieces) (side : Side) : ℝ × (ℝ × ℝ) → ℝ :=
  fun z => D.q0 side z.1 z.2.1 z.2.2
noncomputable def q0xif (D : Pieces) (side : Side) : ℝ × (ℝ × ℝ) → ℝ :=
  fun z => familyXi (layerDomain side) (D.q0 side) z.1 z.2.1 z.2.2
theorem contDiffOn_muf {D : Pieces} {r : ℝ} (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hmu : D.mu side = muSide P φm φp E side) :
    ContDiffOn ℝ 1 (muf P D side) (parDom (layerDomain side) p₀ r) := by
  have hc : ContDiff ℝ 1 (fun t : ℝ => (P.x0 t, t)) :=
    (i.toInputs.hx.of_le (by norm_num)).prodMk contDiff_id
  have ht : ContDiff ℝ 1 (fun t : ℝ => muSide P φm φp E side (P.x0 t) t) :=
    (muSide_contDiffOn_two_closed i side).of_le (by norm_num) |>.comp_contDiff hc
      (fun t => by cases side with | minus => exact interface_mem_left i t | plus => exact interface_mem_right i t)
  have hfun : muf P D side = fun z : ℝ × (ℝ × ℝ) => muSide P φm φp E side (P.x0 z.2.1) z.2.1 := by
    funext z; simp only [muf, hmu]
  rw [hfun]
  exact contDiffOn_tlift ht
theorem muf_periodic {D : Pieces} (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hmuper : ∀ x t, (x, t) ∈ sideDomain P side → D.mu side x (t + P.T) = D.mu side x t)
    (z : ℝ × (ℝ × ℝ)) : muf P D side (zT P.T z) = muf P D side z := by
  simp only [muf, zT, i.h.geometry.interface_periodic z.2.1]
  exact hmuper (P.x0 z.2.1) z.2.1
    (by cases side with | minus => exact interface_mem_left i z.2.1 | plus => exact interface_mem_right i z.2.1)
theorem contDiffOn_phi3f {r : ℝ} (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiffOn ℝ 1 (phi3f P φm φp side) (parDom (layerDomain side) p₀ r) :=
  contDiffOn_tlift (phi3Trace_contDiff i side)
theorem contDiffOn_v1xxf {r : ℝ} (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiffOn ℝ 1 (v1xxf P φm φp E side) (parDom (layerDomain side) p₀ r) :=
  contDiffOn_tlift (v1xxTrace_contDiff i side)
theorem contDiffOn_v2xf {r : ℝ} (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiffOn ℝ 1 (v2xf P φm φp E side) (parDom (layerDomain side) p₀ r) :=
  contDiffOn_tlift (v2xTrace_contDiff i side)
theorem contDiffOn_muxf {r : ℝ} (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiffOn ℝ 1 (muxf P φm φp E side) (parDom (layerDomain side) p₀ r) :=
  contDiffOn_tlift (muxTrace_contDiff i side)
theorem contDiffOn_p1df {r : ℝ} (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (fixed : Fixed P φm φp p₀ Qm Qp) :
    ContDiffOn ℝ 1 (p1df P φm φp Qm Qp E) (parDom (layerDomain side) p₀ r) :=
  contDiffOn_tlift (p1DerivTrace_contDiff i fixed)
theorem contDiffOn_Q1tf {D : Pieces} {r : ℝ} (hp0c : Continuous p₀)
    (hQ1reg : ContDiffOn ℝ 2 (fun z : ℝ × (ℝ × ℝ) => D.Q1 side z.1 z.2.1 z.2.2)
      (parDom (layerDomain side) p₀ r)) :
    ContDiffOn ℝ 1 (Q1tf D side) (parDom (layerDomain side) p₀ r) :=
  contDiffOn_familyT (n := 2) (by norm_num) hp0c hQ1reg (uniqueDiffOn_parDom_left hp0c side r)
theorem contDiffOn_Q1pf {D : Pieces} {r : ℝ} (hp0c : Continuous p₀)
    (hQ1reg : ContDiffOn ℝ 2 (fun z : ℝ × (ℝ × ℝ) => D.Q1 side z.1 z.2.1 z.2.2)
      (parDom (layerDomain side) p₀ r)) :
    ContDiffOn ℝ 1 (Q1pf D side) (parDom (layerDomain side) p₀ r) :=
  contDiffOn_familyP (n := 2) (by norm_num) hQ1reg (uniqueDiffOn_parDom_left hp0c side r)
theorem contDiffOn_Q2f {D : Pieces} {r : ℝ}
    (hQ2c : FamilyClass (layerDomain side) p₀ r (D.Q2 side)) :
    ContDiffOn ℝ 1 (Q2f D side) (parDom (layerDomain side) p₀ r) := hQ2c.joint_c1
theorem contDiffOn_Q2xif {D : Pieces} {r : ℝ}
    (hQ2c : FamilyClass (layerDomain side) p₀ r (D.Q2 side)) :
    ContDiffOn ℝ 1 (Q2xif D side) (parDom (layerDomain side) p₀ r) := hQ2c.xi_c1
theorem contDiffOn_q0f {D : Pieces} {r : ℝ}
    (hq0c : FamilyClass (layerDomain side) p₀ r (D.q0 side)) :
    ContDiffOn ℝ 1 (q0f D side) (parDom (layerDomain side) p₀ r) := hq0c.joint_c1
theorem contDiffOn_q0xif {D : Pieces} {r : ℝ}
    (hq0c : FamilyClass (layerDomain side) p₀ r (D.q0 side)) :
    ContDiffOn ℝ 1 (q0xif D side) (parDom (layerDomain side) p₀ r) := hq0c.xi_c1
theorem Q1tf_periodic {D : Pieces} {r : ℝ} (hp0c : Continuous p₀)
    (hp0per : Function.Periodic p₀ P.T)
    (hQ1per : ∀ ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
      D.Q1 side ξ (t + P.T) p = D.Q1 side ξ t p)
    (z : ℝ × (ℝ × ℝ)) (hξz : z.1 ∈ layerDomain side) (hpz : |z.2.2 - p₀ z.2.1| < r) :
    Q1tf D side (zT P.T z) = Q1tf D side z := by
  simp only [Q1tf, zT, familyT]
  have hcont : Continuous fun q : ℝ => |z.2.2 - p₀ q| :=
    (continuous_const.sub hp0c).abs
  have hpzT : |z.2.2 - p₀ (z.2.1 + P.T)| < r := by simpa only [hp0per z.2.1] using hpz
  have hev : (fun q : ℝ => D.Q1 side z.1 (q + P.T) z.2.2)
      =ᶠ[𝓝 z.2.1] fun q => D.Q1 side z.1 q z.2.2 := by
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hpz)] with q hq
    exact hQ1per z.1 q z.2.2 hξz hq
  rw [← deriv_comp_add_const (f := fun q : ℝ => D.Q1 side z.1 q z.2.2) (a := P.T)]
  exact hev.deriv_eq
theorem Q1pf_periodic {D : Pieces} {r : ℝ}
    (hQ1per : ∀ ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
      D.Q1 side ξ (t + P.T) p = D.Q1 side ξ t p)
    (z : ℝ × (ℝ × ℝ)) (hξz : z.1 ∈ layerDomain side) (hpz : |z.2.2 - p₀ z.2.1| < r) :
    Q1pf D side (zT P.T z) = Q1pf D side z := by
  simp only [Q1pf, zT, familyP]
  have hcont : Continuous fun q : ℝ => |q - p₀ z.2.1| :=
    (continuous_id.sub continuous_const).abs
  have hev : (fun q : ℝ => D.Q1 side z.1 (z.2.1 + P.T) q)
      =ᶠ[𝓝 z.2.2] fun q => D.Q1 side z.1 z.2.1 q := by
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hpz)] with q hq
    exact hQ1per z.1 z.2.1 q hξz hq
  exact hev.deriv_eq
private theorem familyXi_periodic {F : Family} {r : ℝ}
    (hper : ∀ ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
      F ξ (t + P.T) p = F ξ t p)
    (z : ℝ × (ℝ × ℝ)) (hξz : z.1 ∈ layerDomain side) (hpz : |z.2.2 - p₀ z.2.1| < r) :
    familyXi (layerDomain side) F z.1 (z.2.1 + P.T) z.2.2 =
      familyXi (layerDomain side) F z.1 z.2.1 z.2.2 := by
  simp only [familyXi]
  exact derivWithin_congr (fun y hy => hper y z.2.1 z.2.2 hy hpz)
    (hper z.1 z.2.1 z.2.2 hξz hpz)
noncomputable def MfO (P : EquationData) (φm φp : Field) (side : Side) (E : ℝ) :
    ℝ × (ℝ × ℝ) → ℝ :=
  fun z => (2 : ℝ)⁻¹ * idf z ^ 2 * jf P φm φp side z + idf z * zf P φm φp side E z +
    outer2Frozen P φm φp E side (P.x0 z.2.1) z.2.1
noncomputable def A1Of (P : EquationData) (φm φp : Field) (side : Side) (E : ℝ) :
    ℝ × (ℝ × ℝ) → ℝ :=
  fun z => Abaruf P φm φp side E z * Lf P φm φp side E z +
    idf z * Abarxf P φm φp side E z + Abaref P φm φp side E z
noncomputable def Q1BarW3f (P : EquationData) (φm φp : Field) (p₀ : ℝ → ℝ) (D : Pieces)
    (side : Side) (E σ : ℝ) : ℝ × (ℝ × ℝ) → ℝ :=
  fun z =>
    let Z2 := Q2f D side z + σ * q0f D side z
    let Z2xi := Q2xif D side z + σ * q0xif D side z
    let hL := Bf P D φm φp side E z
    let hO := Lf P φm φp side E z
    let kL := Mf P D φm φp side E z + σ * muf P D side z + Z2
    let kO := MfO P φm φp side E z + σ * muSide P φm φp E side (P.x0 z.2.1) z.2.1
    let vx := v2xf P φm φp E side z + σ * muxf P φm φp E side z
    let B3 := idf z * vx + (1 / 2 : ℝ) * idf z ^ 2 * v1xxf P φm φp E side z +
      (1 / 6 : ℝ) * idf z ^ 3 * phi3f P φm φp side z
    let D0 := hf P φm φp side z
    let D1 := zf P φm φp side E z + idf z * jf P φm φp side z
    let D2 := vx + idf z * v1xxf P φm φp E side z +
      (1 / 2 : ℝ) * idf z ^ 2 * phi3f P φm φp side z
    let b4 := base4 P φm φp D side z
    let t4 := traceBoxCurve P (outer φm φp side) z.2.1
    let A2L := pathSecond4 P E side (full (sideA P side)) b4 z.1 hL kL
    let A2O := pathSecond4 P E side (full (sideA P side)) t4 z.1 hO kO
    let A3L := pathThird4 P E side (full (sideA P side)) b4 z.1 hL kL B3
    let F2L := pathSecond4 P E side (full (sideF P side)) b4 z.1 hL kL
    let F2O := pathSecond4 P E side (full (sideF P side)) t4 z.1 hO kO
    cf P z * Z2xi - Q1tf D side z - rhof p₀ z * Q1pf D side z -
      A3L * Phif D side z - A2L * Q1xif D side z - A1f P D φm φp side E z * Z2xi -
      (A2L - A2O) * D0 - (A1f P D φm φp side E z - A1Of P φm φp side E z) * D1 -
      (A0f P φm φp D side z - Abarf P φm φp side z) * D2 - (F2L - F2O)
noncomputable def Q1BarS4fun (P : EquationData) (φm φp Qm Qp : Field) (p₀ : ℝ → ℝ)
    (D : Pieces) (side : Side) (E σ : ℝ) : ℝ × (ℝ × ℝ) → ℝ :=
  fun z => -σ * (Q1BarW3f P φm φp p₀ D side E σ z -
    p1df P φm φp Qm Qp E z * Q0pf D side z)
theorem contDiffOn_Q1BarS4fun {D : Pieces} {r : ℝ}
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (hO : ContDiffOn ℝ 1 (Function.uncurry (D.outer2 side)) (sideDomain P side))
    (hQ0 : ∀ s, D.Q0 s = Q0cand P φm φp s)
    (hQ0c : FamilyClass (layerDomain side) p₀ r (D.Q0 side))
    (hQ1c : FamilyClass (layerDomain side) p₀ r (D.Q1 side))
    (hQ1reg : ContDiffOn ℝ 2 (fun z : ℝ × (ℝ × ℝ) => D.Q1 side z.1 z.2.1 z.2.2)
      (parDom (layerDomain side) p₀ r))
    (hQ2c : FamilyClass (layerDomain side) p₀ r (D.Q2 side))
    (hq0c : FamilyClass (layerDomain side) p₀ r (D.q0 side))
    (hmu : D.mu side = muSide P φm φp E side)
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t)
    (hp0 : ContDiff ℝ 3 p₀) (σ : ℝ) :
    ContDiffOn ℝ 1 (Q1BarS4fun P φm φp Qm Qp p₀ D side E σ) (parDom (layerDomain side) p₀ r) := by
  have i := i4.toSimple
  have hp0c := hp0.continuous
  have hA4 := sideA_contDiffOn_four i4 side
  have hF4 := sideF_contDiffOn_four i4 side
  have hidf : ContDiffOn ℝ 1 idf (parDom (layerDomain side) p₀ r) := contDiffOn_idf
  have hhf := contDiffOn_hf i (r := r) (side := side)
  have hjf := contDiffOn_jf i D (r := r) (side := side)
  have hzf := contDiffOn_zf i D (r := r) (side := side)
  have hwf := contDiffOn_wf i (r := r) (side := side)
  have hvf := contDiffOn_vf i hO (r := r) (side := side)
  have hcf := contDiffOn_cf i (r := r) (side := side)
  have hrhof : ContDiffOn ℝ 1 (rhof p₀) (parDom (layerDomain side) p₀ r) :=
    contDiffOn_rhof (hp0 := hp0)
  have hPhif := contDiffOn_Phif hQ0c (side := side)
  have hQ1f := contDiffOn_Q1f hQ1c (side := side)
  have hQ1xif := contDiffOn_Q1xif hQ1c (side := side)
  have hQ0pf := contDiffOn_Q0pf i hQ0 htube (side := side)
  have hA0f := contDiffOn_A0f i hQ0 hQ0c htube (side := side)
  have hAbarf := contDiffOn_Abarf i (r := r) (side := side)
  have hAbaruf := contDiffOn_Abaruf i (r := r) (side := side)
  have hAbarxf := contDiffOn_Abarxf i (r := r) (side := side)
  have hAbaref := contDiffOn_Abaref i (r := r) (side := side)
  have hA02f := contDiffOn_A02f i hQ0 hQ0c htube (side := side)
  have hA12f := contDiffOn_A12f i hQ0 hQ0c htube (side := side)
  have hAe2f := contDiffOn_Ae2f i hQ0 hQ0c htube (side := side)
  have hmuf := contDiffOn_muf i hmu (r := r) (side := side)
  have hmuO : ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) =>
      muSide P φm φp E side (P.x0 z.2.1) z.2.1) (parDom (layerDomain side) p₀ r) := by
    have hEq : (fun z : ℝ × (ℝ × ℝ) => muSide P φm φp E side (P.x0 z.2.1) z.2.1) =
        muf P D side := by funext z; simp only [muf, hmu]
    rw [hEq]; exact hmuf
  have hvO : ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) =>
      outer2Frozen P φm φp E side (P.x0 z.2.1) z.2.1) (parDom (layerDomain side) p₀ r) :=
    contDiffOn_tlift (outer2Frozen_trace_contDiff i)
  have hphi3 := contDiffOn_phi3f i (r := r) (side := side)
  have hv1xx := contDiffOn_v1xxf i (r := r) (side := side)
  have hv2x := contDiffOn_v2xf i (r := r) (side := side)
  have hmux := contDiffOn_muxf i (r := r) (side := side)
  have hp1d := contDiffOn_p1df i fixed (r := r) (side := side)
  have hQ1tf := contDiffOn_Q1tf hp0c hQ1reg
  have hQ1pf := contDiffOn_Q1pf hp0c hQ1reg
  have hQ2f := contDiffOn_Q2f hQ2c
  have hQ2xif := contDiffOn_Q2xif hQ2c
  have hq0f := contDiffOn_q0f hq0c
  have hq0xif := contDiffOn_q0xif hq0c
  have hLf : ContDiffOn ℝ 1 (Lf P φm φp side E) (parDom (layerDomain side) p₀ r) :=
    (hidf.mul hhf).add hwf
  have hBf : ContDiffOn ℝ 1 (Bf P D φm φp side E) (parDom (layerDomain side) p₀ r) :=
    hLf.add hQ1f
  have hMf : ContDiffOn ℝ 1 (Mf P D φm φp side E) (parDom (layerDomain side) p₀ r) :=
    (((contDiffOn_const.mul (hidf.pow 2)).mul hjf).add (hidf.mul hzf)).add hvf
  have hMfO : ContDiffOn ℝ 1 (MfO P φm φp side E) (parDom (layerDomain side) p₀ r) :=
    (((contDiffOn_const.mul (hidf.pow 2)).mul hjf).add (hidf.mul hzf)).add hvO
  have hA1f : ContDiffOn ℝ 1 (A1f P D φm φp side E) (parDom (layerDomain side) p₀ r) :=
    ((hA02f.mul hBf).add (hidf.mul hA12f)).add hAe2f
  have hA1Of : ContDiffOn ℝ 1 (A1Of P φm φp side E) (parDom (layerDomain side) p₀ r) :=
    ((hAbaruf.mul hLf).add (hidf.mul hAbarxf)).add hAbaref
  have hZ2f : ContDiffOn ℝ 1 (fun z => Q2f D side z + σ * q0f D side z)
      (parDom (layerDomain side) p₀ r) := hQ2f.add (contDiffOn_const.mul hq0f)
  have hZ2xif : ContDiffOn ℝ 1 (fun z => Q2xif D side z + σ * q0xif D side z)
      (parDom (layerDomain side) p₀ r) := hQ2xif.add (contDiffOn_const.mul hq0xif)
  have hkL : ContDiffOn ℝ 1 (fun z => Mf P D φm φp side E z + σ * muf P D side z +
      (Q2f D side z + σ * q0f D side z)) (parDom (layerDomain side) p₀ r) :=
    (hMf.add (contDiffOn_const.mul hmuf)).add hZ2f
  have hkO : ContDiffOn ℝ 1 (fun z => MfO P φm φp side E z +
      σ * muSide P φm φp E side (P.x0 z.2.1) z.2.1) (parDom (layerDomain side) p₀ r) :=
    hMfO.add (contDiffOn_const.mul hmuO)
  have hvx : ContDiffOn ℝ 1 (fun z => v2xf P φm φp E side z + σ * muxf P φm φp E side z)
      (parDom (layerDomain side) p₀ r) := hv2x.add (contDiffOn_const.mul hmux)
  have hB3 : ContDiffOn ℝ 1 (fun z => idf z * (v2xf P φm φp E side z + σ * muxf P φm φp E side z) +
      (1 / 2 : ℝ) * idf z ^ 2 * v1xxf P φm φp E side z +
      (1 / 6 : ℝ) * idf z ^ 3 * phi3f P φm φp side z) (parDom (layerDomain side) p₀ r) :=
    ((hidf.mul hvx).add ((contDiffOn_const.mul (hidf.pow 2)).mul hv1xx)).add
      ((contDiffOn_const.mul (hidf.pow 3)).mul hphi3)
  have hD1 : ContDiffOn ℝ 1 (fun z => zf P φm φp side E z + idf z * jf P φm φp side z)
      (parDom (layerDomain side) p₀ r) := hzf.add (hidf.mul hjf)
  have hD2 : ContDiffOn ℝ 1 (fun z => (v2xf P φm φp E side z + σ * muxf P φm φp E side z) +
      idf z * v1xxf P φm φp E side z + (1 / 2 : ℝ) * idf z ^ 2 * phi3f P φm φp side z)
      (parDom (layerDomain side) p₀ r) :=
    (hvx.add (hidf.mul hv1xx)).add ((contDiffOn_const.mul (hidf.pow 2)).mul hphi3)
  have hA2L := contDiffOn_pathSecond4_base4 i (hA4.of_le (by norm_num)) hQ0 hQ0c htube hBf hkL
  have hA2O := contDiffOn_pathSecond4_trace4 i (hA4.of_le (by norm_num)) hLf hkO
  have hA3L := contDiffOn_pathThird4_base4 i hA4 hQ0 hQ0c htube hBf hkL hB3
  have hF2L := contDiffOn_pathSecond4_base4 i (hF4.of_le (by norm_num)) hQ0 hQ0c htube hBf hkL
  have hF2O := contDiffOn_pathSecond4_trace4 i (hF4.of_le (by norm_num)) hLf hkO
  have hW3 : ContDiffOn ℝ 1 (Q1BarW3f P φm φp p₀ D side E σ) (parDom (layerDomain side) p₀ r) := by
    unfold Q1BarW3f
    dsimp only
    exact (((((((((hcf.mul hZ2xif).sub hQ1tf).sub (hrhof.mul hQ1pf)).sub
      (hA3L.mul hPhif)).sub (hA2L.mul hQ1xif)).sub (hA1f.mul hZ2xif)).sub
      ((hA2L.sub hA2O).mul hhf)).sub ((hA1f.sub hA1Of).mul hD1)).sub
      ((hA0f.sub hAbarf).mul hD2)).sub (hF2L.sub hF2O)
  unfold Q1BarS4fun
  exact contDiffOn_const.mul (hW3.sub (hp1d.mul hQ0pf))
theorem Q1BarS4fun_periodic {D : Pieces} {r : ℝ}
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (hp0c : Continuous p₀) (hp0per : Function.Periodic p₀ P.T)
    (hQ0 : ∀ s, D.Q0 s = Q0cand P φm φp s)
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t)
    (hO2eq : D.outer2 side = outer2Frozen P φm φp E side)
    (hmueq : D.mu side = muSide P φm φp E side)
    (hQ0per : ∀ ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
      D.Q0 side ξ (t + P.T) p = D.Q0 side ξ t p)
    (hQ1per : ∀ ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
      D.Q1 side ξ (t + P.T) p = D.Q1 side ξ t p)
    (hQ2per : ∀ ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
      D.Q2 side ξ (t + P.T) p = D.Q2 side ξ t p)
    (hq0per : ∀ ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
      D.q0 side ξ (t + P.T) p = D.q0 side ξ t p)
    (σ : ℝ) {z : ℝ × (ℝ × ℝ)}
    (hξz : z.1 ∈ layerDomain side) (hpz : |z.2.2 - p₀ z.2.1| < r) :
    Q1BarS4fun P φm φp Qm Qp p₀ D side E σ (zT P.T z) =
      Q1BarS4fun P φm φp Qm Qp p₀ D side E σ z := by
  have i := i4.toSimple
  have hO2per : ∀ t, D.outer2 side (P.x0 (t + P.T)) (t + P.T) = D.outer2 side (P.x0 t) t := by
    intro t
    rw [hO2eq, i.h.geometry.interface_periodic t]
    exact outer2Frozen_periodic i side (P.x0 t) t
      (by cases side with | minus => exact interface_mem_left i t | plus => exact interface_mem_right i t)
  have hmuper : ∀ x t, (x, t) ∈ sideDomain P side → D.mu side x (t + P.T) = D.mu side x t := by
    intro x t hx
    rw [hmueq]
    exact mu_periodic i side x t hx
  have hq : base3 P φm φp D side z.1 z.2.1 z.2.2 ∈ boxT P E side z.2.1 :=
    base3_mem_boxT i hQ0 hξz hpz htube
  have hb4_mem : base4 P φm φp D side z ∈ coefBox P E side :=
    base4_mem i hQ0 hξz hpz htube
  have hb4_shift : base4 P φm φp D side (zT P.T z) =
      base4 P φm φp D side z + (1 : ℤ) • boxShift P.T := by
    simp only [one_zsmul, zT, base4, boxShift, Prod.mk_add_mk, add_zero, zero_add,
      hQ0per z.1 z.2.1 z.2.2 hξz hpz]
    rw [outer_trace_periodic i side z.2.1, i.h.geometry.interface_periodic z.2.1]
  have ht4_shift : traceBoxCurve P (outer φm φp side) (zT P.T z).2.1 =
      traceBoxCurve P (outer φm φp side) z.2.1 + (1 : ℤ) • boxShift P.T := by
    simp only [one_zsmul, zT]
    exact traceBoxCurve_shift i z.2.1
  have ht4_mem : traceBoxCurve P (outer φm φp side) z.2.1 ∈ coefBox P E side :=
    traceBoxCurve_mem_coefBox i z.2.1
  have hpA1 : ∀ (v : (ℝ × ℝ) × ℝ),
      psiDir4 P E side (full (sideA P side)) v (base4 P φm φp D side (zT P.T z)) =
      psiDir4 P E side (full (sideA P side)) v (base4 P φm φp D side z) := fun v => by
    rw [hb4_shift]; exact psiDir4_shift i (fullA_add_zsmul i) v 1 _ hb4_mem
  have hpA2 : ∀ (v₁ v₂ : (ℝ × ℝ) × ℝ),
      psi2Dir4 P E side (full (sideA P side)) v₁ v₂ (base4 P φm φp D side (zT P.T z)) =
      psi2Dir4 P E side (full (sideA P side)) v₁ v₂ (base4 P φm φp D side z) := fun v₁ v₂ => by
    rw [hb4_shift]; exact psi2Dir4_shift i (fullA_add_zsmul i) v₁ v₂ 1 _ hb4_mem
  have hpA3 : ∀ (v₁ v₂ v₃ : (ℝ × ℝ) × ℝ),
      psi3Dir4 P E side (full (sideA P side)) v₁ v₂ v₃ (base4 P φm φp D side (zT P.T z)) =
      psi3Dir4 P E side (full (sideA P side)) v₁ v₂ v₃ (base4 P φm φp D side z) := fun v₁ v₂ v₃ => by
    rw [hb4_shift]; exact psi3Dir4_shift i (fullA_add_zsmul i) v₁ v₂ v₃ 1 _ hb4_mem
  have hpA1O : ∀ (v : (ℝ × ℝ) × ℝ),
      psiDir4 P E side (full (sideA P side)) v (traceBoxCurve P (outer φm φp side) (zT P.T z).2.1) =
      psiDir4 P E side (full (sideA P side)) v (traceBoxCurve P (outer φm φp side) z.2.1) := fun v => by
    rw [ht4_shift]; exact psiDir4_shift i (fullA_add_zsmul i) v 1 _ ht4_mem
  have hpA2O : ∀ (v₁ v₂ : (ℝ × ℝ) × ℝ),
      psi2Dir4 P E side (full (sideA P side)) v₁ v₂ (traceBoxCurve P (outer φm φp side) (zT P.T z).2.1) =
      psi2Dir4 P E side (full (sideA P side)) v₁ v₂ (traceBoxCurve P (outer φm φp side) z.2.1) := fun v₁ v₂ => by
    rw [ht4_shift]; exact psi2Dir4_shift i (fullA_add_zsmul i) v₁ v₂ 1 _ ht4_mem
  have hpF1 : ∀ (v : (ℝ × ℝ) × ℝ),
      psiDir4 P E side (full (sideF P side)) v (base4 P φm φp D side (zT P.T z)) =
      psiDir4 P E side (full (sideF P side)) v (base4 P φm φp D side z) := fun v => by
    rw [hb4_shift]; exact psiDir4_shift i (fullF_add_zsmul i) v 1 _ hb4_mem
  have hpF2 : ∀ (v₁ v₂ : (ℝ × ℝ) × ℝ),
      psi2Dir4 P E side (full (sideF P side)) v₁ v₂ (base4 P φm φp D side (zT P.T z)) =
      psi2Dir4 P E side (full (sideF P side)) v₁ v₂ (base4 P φm φp D side z) := fun v₁ v₂ => by
    rw [hb4_shift]; exact psi2Dir4_shift i (fullF_add_zsmul i) v₁ v₂ 1 _ hb4_mem
  have hpF1O : ∀ (v : (ℝ × ℝ) × ℝ),
      psiDir4 P E side (full (sideF P side)) v (traceBoxCurve P (outer φm φp side) (zT P.T z).2.1) =
      psiDir4 P E side (full (sideF P side)) v (traceBoxCurve P (outer φm φp side) z.2.1) := fun v => by
    rw [ht4_shift]; exact psiDir4_shift i (fullF_add_zsmul i) v 1 _ ht4_mem
  have hpF2O : ∀ (v₁ v₂ : (ℝ × ℝ) × ℝ),
      psi2Dir4 P E side (full (sideF P side)) v₁ v₂ (traceBoxCurve P (outer φm φp side) (zT P.T z).2.1) =
      psi2Dir4 P E side (full (sideF P side)) v₁ v₂ (traceBoxCurve P (outer φm φp side) z.2.1) := fun v₁ v₂ => by
    rw [ht4_shift]; exact psi2Dir4_shift i (fullF_add_zsmul i) v₁ v₂ 1 _ ht4_mem
  have hidf : idf (zT P.T z) = idf z := rfl
  have hQ2p : Q2f D side (zT P.T z) = Q2f D side z := hQ2per z.1 z.2.1 z.2.2 hξz hpz
  have hq0p : q0f D side (zT P.T z) = q0f D side z := hq0per z.1 z.2.1 z.2.2 hξz hpz
  have hQ2xip : Q2xif D side (zT P.T z) = Q2xif D side z := familyXi_periodic hQ2per z hξz hpz
  have hq0xip : q0xif D side (zT P.T z) = q0xif D side z := familyXi_periodic hq0per z hξz hpz
  have hQ1tp : Q1tf D side (zT P.T z) = Q1tf D side z := Q1tf_periodic hp0c hp0per hQ1per z hξz hpz
  have hQ1pp : Q1pf D side (zT P.T z) = Q1pf D side z := Q1pf_periodic hQ1per z hξz hpz
  have hmup : muf P D side (zT P.T z) = muf P D side z := muf_periodic i hmuper z
  have hmuOp : muSide P φm φp E side (P.x0 (zT P.T z).2.1) (zT P.T z).2.1 =
      muSide P φm φp E side (P.x0 z.2.1) z.2.1 := by
    rw [← hmueq]; exact muf_periodic i hmuper z
  have hO2Op : outer2Frozen P φm φp E side (P.x0 (zT P.T z).2.1) (zT P.T z).2.1 =
      outer2Frozen P φm φp E side (P.x0 z.2.1) z.2.1 := by
    rw [← hO2eq]; exact vf_periodic hO2per z
  have hphi3p : phi3f P φm φp side (zT P.T z) = phi3f P φm φp side z := phi3Trace_periodic i side z.2.1
  have hv1xxp : v1xxf P φm φp E side (zT P.T z) = v1xxf P φm φp E side z := v1xxTrace_periodic i side z.2.1
  have hv2xp : v2xf P φm φp E side (zT P.T z) = v2xf P φm φp E side z := v2xTrace_periodic i side z.2.1
  have hmuxp : muxf P φm φp E side (zT P.T z) = muxf P φm φp E side z := muxTrace_periodic i side z.2.1
  have hp1dp : p1df P φm φp Qm Qp E (zT P.T z) = p1df P φm φp Qm Qp E z :=
    p1DerivTrace_periodic i fixed z.2.1
  have hBp := Bf_periodic i hQ1per z hξz hpz
  have hLp := Lf_periodic (side := side) i z
  have hMp := Mf_periodic (side := side) i hO2per z
  have hMOp : MfO P φm φp side E (zT P.T z) = MfO P φm φp side E z := by
    simp only [MfO, hidf, jf_periodic i D z, zf_periodic i D z, hO2Op]
  have hA1p := A1f_periodic i hQ0per hQ1per hq hξz hpz
  have hA1Op : A1Of P φm φp side E (zT P.T z) = A1Of P φm φp side E z := by
    simp only [A1Of, hidf, hLp, Abaruf_periodic i z, Abarxf_periodic i z, Abaref_periodic i z]
  have hA0p := A0f_periodic (side := side) i hQ0per hq hξz hpz
  have hAbarp := Abarf_periodic (side := side) i z
  have hA2Lp : pathSecond4 P E side (full (sideA P side)) (base4 P φm φp D side (zT P.T z))
      (zT P.T z).1 (Bf P D φm φp side E (zT P.T z))
      (Mf P D φm φp side E (zT P.T z) + σ * muf P D side (zT P.T z) +
        (Q2f D side (zT P.T z) + σ * q0f D side (zT P.T z))) =
      pathSecond4 P E side (full (sideA P side)) (base4 P φm φp D side z) z.1
        (Bf P D φm φp side E z)
        (Mf P D φm φp side E z + σ * muf P D side z + (Q2f D side z + σ * q0f D side z)) := by
    simp only [pathSecond4, hidf, hpA1, hpA2, hBp, hMp, hmup, hQ2p, hq0p]; rfl
  have hA2Op : pathSecond4 P E side (full (sideA P side))
      (traceBoxCurve P (outer φm φp side) (zT P.T z).2.1) (zT P.T z).1
      (Lf P φm φp side E (zT P.T z))
      (MfO P φm φp side E (zT P.T z) +
        σ * muSide P φm φp E side (P.x0 (zT P.T z).2.1) (zT P.T z).2.1) =
      pathSecond4 P E side (full (sideA P side))
        (traceBoxCurve P (outer φm φp side) z.2.1) z.1 (Lf P φm φp side E z)
        (MfO P φm φp side E z + σ * muSide P φm φp E side (P.x0 z.2.1) z.2.1) := by
    simp only [pathSecond4, hidf, hpA1O, hpA2O, hLp, hMOp, hmuOp]; rfl
  have hF2Lp : pathSecond4 P E side (full (sideF P side)) (base4 P φm φp D side (zT P.T z))
      (zT P.T z).1 (Bf P D φm φp side E (zT P.T z))
      (Mf P D φm φp side E (zT P.T z) + σ * muf P D side (zT P.T z) +
        (Q2f D side (zT P.T z) + σ * q0f D side (zT P.T z))) =
      pathSecond4 P E side (full (sideF P side)) (base4 P φm φp D side z) z.1
        (Bf P D φm φp side E z)
        (Mf P D φm φp side E z + σ * muf P D side z + (Q2f D side z + σ * q0f D side z)) := by
    simp only [pathSecond4, hidf, hpF1, hpF2, hBp, hMp, hmup, hQ2p, hq0p]; rfl
  have hF2Op : pathSecond4 P E side (full (sideF P side))
      (traceBoxCurve P (outer φm φp side) (zT P.T z).2.1) (zT P.T z).1
      (Lf P φm φp side E (zT P.T z))
      (MfO P φm φp side E (zT P.T z) +
        σ * muSide P φm φp E side (P.x0 (zT P.T z).2.1) (zT P.T z).2.1) =
      pathSecond4 P E side (full (sideF P side))
        (traceBoxCurve P (outer φm φp side) z.2.1) z.1 (Lf P φm φp side E z)
        (MfO P φm φp side E z + σ * muSide P φm φp E side (P.x0 z.2.1) z.2.1) := by
    simp only [pathSecond4, hidf, hpF1O, hpF2O, hLp, hMOp, hmuOp]; rfl
  have hA3Lp : pathThird4 P E side (full (sideA P side)) (base4 P φm φp D side (zT P.T z))
      (zT P.T z).1 (Bf P D φm φp side E (zT P.T z))
      (Mf P D φm φp side E (zT P.T z) + σ * muf P D side (zT P.T z) +
        (Q2f D side (zT P.T z) + σ * q0f D side (zT P.T z)))
      (idf (zT P.T z) * (v2xf P φm φp E side (zT P.T z) + σ * muxf P φm φp E side (zT P.T z)) +
        (1 / 2 : ℝ) * idf (zT P.T z) ^ 2 * v1xxf P φm φp E side (zT P.T z) +
        (1 / 6 : ℝ) * idf (zT P.T z) ^ 3 * phi3f P φm φp side (zT P.T z)) =
      pathThird4 P E side (full (sideA P side)) (base4 P φm φp D side z) z.1
        (Bf P D φm φp side E z)
        (Mf P D φm φp side E z + σ * muf P D side z + (Q2f D side z + σ * q0f D side z))
        (idf z * (v2xf P φm φp E side z + σ * muxf P φm φp E side z) +
          (1 / 2 : ℝ) * idf z ^ 2 * v1xxf P φm φp E side z +
          (1 / 6 : ℝ) * idf z ^ 3 * phi3f P φm φp side z) := by
    simp only [pathThird4, hidf, hpA1, hpA2, hpA3, hBp, hMp, hmup, hQ2p, hq0p, hv2xp, hmuxp,
      hv1xxp, hphi3p]; rfl
  simp only [Q1BarS4fun, Q1BarW3f]
  rw [hA2Lp, hA2Op, hA3Lp, hF2Lp, hF2Op,
    cf_periodic i z, hQ2xip, hq0xip, hQ1tp, rhof_periodic (hp0per := hp0per) z, hQ1pp,
    Phif_periodic hQ0per z hξz hpz, Q1xif_periodic hQ1per z hξz hpz, hA1p,
    hf_periodic i z, hA1Op, zf_periodic i D z, jf_periodic i D z, hA0p, hAbarp,
    hv2xp, hmuxp, hv1xxp, hphi3p, hp1dp, Q0pf_periodic hQ0per z hξz hpz]
  simp only [hidf]
theorem q1ExplicitSource_eq_Q1BarS4fun {D : Pieces} {r : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hQ0 : ∀ s, D.Q0 s = Q0cand P φm φp s)
    (hQ2c : FamilyClass (layerDomain side) p₀ r (D.Q2 side))
    (hq0c : FamilyClass (layerDomain side) p₀ r (D.q0 side))
    (hOeq : D.outer2 side = outer2Frozen P φm φp E side)
    (hmueq : D.mu side = muSide P φm φp E side)
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t)
    (σ : ℝ) {ξ t p : ℝ} (hξ : ξ ∈ layerDomain side) (hp : |p - p₀ t| < r) :
    q1ExplicitSource (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) D side σ ξ t p =
      Q1BarS4fun P φm φp Qm Qp p₀ D side E σ (ξ, (t, p)) := by
  have hA3 := sideA_contDiffOn_three i side
  have hF2 := sideF_contDiffOn_two i side
  have hF3 := sideF_contDiffOn_three i side
  have hqL : base3 P φm φp D side ξ t p ∈ boxT P E side t :=
    base3_mem_boxT (z := (ξ, (t, p))) i hQ0 hξ hp htube
  have hqO : ifaceBox P φm φp side t ∈ boxT P E side t := ifaceBox_mem_boxT i side t
  have hZ2xi : familyXi (layerDomain side) (fun y τ q => D.Q2 side y τ q + σ * D.q0 side y τ q) ξ t p =
      familyXi (layerDomain side) (D.Q2 side) ξ t p + σ * familyXi (layerDomain side) (D.q0 side) ξ t p :=
    ((hQ2c.has_xi ξ t p hξ hp).add ((hq0c.has_xi ξ t p hξ hp).const_mul σ)).derivWithin
      (layerDomain_uniqueDiff side hξ)
  have hAsl : ∀ r ∈ boxT P E side t, asl P side t r = full (sideA P side) (sliceL t r) := fun _ _ => rfl
  have hFsl : ∀ r ∈ boxT P E side t, fsl P side t r = full (sideF P side) (sliceL t r) := fun _ _ => rfl
  have hA2L := pathSecond_boxT_eq_pathSecond4 (P := P) (E := E) (side := side) i hqL
    (hA3.of_le (by norm_num)) hAsl ξ
  have hA2O := pathSecond_boxT_eq_pathSecond4 (P := P) (E := E) (side := side) i hqO
    (hA3.of_le (by norm_num)) hAsl ξ
  have hA3L := pathThird_boxT_eq_pathThird4 (P := P) (E := E) (side := side) i hqL hA3 hAsl ξ
  have hF2L := pathSecond_boxT_eq_pathSecond4 (P := P) (E := E) (side := side) i hqL hF2 hFsl ξ
  have hF2O := pathSecond_boxT_eq_pathSecond4 (P := P) (E := E) (side := side) i hqO hF2 hFsl ξ
  simp only [q1ExplicitSource, q1W3, q1A3, q1F2, pathA3, pathF2]
  rw [show ((outer φm φp side (P.x0 t) t, P.x0 t), (0 : ℝ)) = ifaceBox P φm φp side t from rfl]
  rw [hZ2xi, hA2L, hA2O, hA3L, hF2L, hF2O]
  simp only [q2Scalars, q1OuterScalars, Q2Scalars.A0, Q2Scalars.A1, Q2Scalars.B, Q2Scalars.M,
    Q2Scalars.L]
  rw [show ((outer φm φp side (P.x0 t) t, P.x0 t), (0 : ℝ)) = ifaceBox P φm φp side t from rfl]
  rw [iface_Abar_eq t, iface_Abaru_eq i t, iface_Abarx_eq i t, iface_Abare_eq i t]
  rw [sliceL_base3 D (ξ, (t, p))]
  rw [show sliceL t (ifaceBox P φm φp side t) = traceBoxCurve P (outer φm φp side) t from rfl]
  dsimp only [Q1BarS4fun, Q1BarW3f, A1Of, MfO, A1f, Bf, Mf, Lf, A0f, A02f, A12f, Ae2f,
    Abarf, Abaruf, Abarxf, Abaref, Phif, Q1f, Q1xif, Q0pf, Q1tf, Q1pf, Q2f, Q2xif, q0f, q0xif,
    muf, phi3f, v1xxf, v2xf, muxf, p1df, phi3Trace, v1xxTrace, v2xTrace, muxTrace, p1DerivTrace,
    hf, jf, zf, wf, vf, cf, rhof, idf, wTrace, vTrace, jTrace, zTrace,
    pathSecond4, pathThird4, psiDir4, psi2Dir4, psi3Dir4, asl, full, sliceL, base4, traceBoxCurve]
  rw [hTrace_eq i t, hOeq, hmueq]
  simp only [add_zero]
theorem c4StagePack_q1ExplicitSource_contDiffOn_one
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (σ : ℝ) :
    ContDiffOn ℝ 1
      (fun z : ℝ × (ℝ × ℝ) => q1ExplicitSource (P := P) (φm := φm) (φp := φp)
        (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
        (c4StagePiecesQ2P2 i4 fixed remaining) side σ z.1 z.2.1 z.2.2)
      (layerDomain side ×ˢ parameterDomain p₀ (c4StagePack i4 fixed).r_com) := by
  let D := c4StagePiecesQ2P2 i4 fixed remaining
  obtain ⟨_, _, _, _, L⟩ := c4StagePack_exists_Q2P2StageLaws i4 fixed remaining
  have hS4 := contDiffOn_Q1BarS4fun i4 fixed
    (outer2Frozen_contDiffOn_one_closed (P := P) (side := side) i4.toSimple)
    (fun _ => rfl) (L.stageLaws.Q0_family_class side) (L.stageLaws.Q1_family_class side)
    (L.stageLaws.Q1_parameter_regular side) (L.family_class_Q2 side)
    (L.stageLaws.q0_family_class side) rfl L.stageLaws.tube_inside (contDiff_p0 i4.toSimple) σ
  refine hS4.congr (fun z hz => ?_)
  exact q1ExplicitSource_eq_Q1BarS4fun i4.toSimple (fun _ => rfl)
    (L.family_class_Q2 side) (L.stageLaws.q0_family_class side) rfl rfl
    L.stageLaws.tube_inside σ hz.1 hz.2
theorem c4StagePack_q1ExplicitSource_periodic
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (σ : ℝ) {ξ t p : ℝ}
    (hξ : ξ ∈ layerDomain side) (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    let D := c4StagePiecesQ2P2 i4 fixed remaining
    q1ExplicitSource (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) D side σ ξ (t + P.T) p =
      q1ExplicitSource (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
        (p₀ := p₀) (E := E) D side σ ξ t p := by
  obtain ⟨_, _, _, _, L⟩ := c4StagePack_exists_Q2P2StageLaws i4 fixed remaining
  have hpT : |p - p₀ (t + P.T)| < (c4StagePack i4 fixed).r_com := by
    simpa only [i4.toSimple.tr.periodic t] using hp
  have h1 := q1ExplicitSource_eq_Q1BarS4fun (Qm := Qm) (Qp := Qp)
    (D := c4StagePiecesQ2P2 i4 fixed remaining)
    i4.toSimple (fun _ => rfl) (L.family_class_Q2 side) (L.stageLaws.q0_family_class side)
    rfl rfl L.stageLaws.tube_inside σ hξ hpT
  have h2 := q1ExplicitSource_eq_Q1BarS4fun (Qm := Qm) (Qp := Qp)
    (D := c4StagePiecesQ2P2 i4 fixed remaining)
    i4.toSimple (fun _ => rfl) (L.family_class_Q2 side) (L.stageLaws.q0_family_class side)
    rfl rfl L.stageLaws.tube_inside σ hξ hp
  have h3 := Q1BarS4fun_periodic (D := c4StagePiecesQ2P2 i4 fixed remaining)
    i4 fixed (contDiff_p0 i4.toSimple).continuous
    i4.toSimple.tr.periodic (fun _ => rfl) L.stageLaws.tube_inside rfl rfl
    (L.stageLaws.Q0_periodic side) (L.stageLaws.Q1_periodic side)
    (L.layer_periodic_Q2 side) (L.stageLaws.q0_periodic side) σ (z := (ξ, (t, p))) hξ hp
  exact h1.trans (h3.trans h2.symm)
theorem c4StagePack_q1Source_contDiffOn_one
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (hm : DiplomPhysical.Pullback.Rev15.StrictSideMargin P φm φp)
    (side : Side) (σ : ℝ) :
    ContDiffOn ℝ 1
      (fun z : ℝ × (ℝ × ℝ) => q1Source P φm φp Qm Qp p₀ E
        (c4StagePiecesQ2P2 i4 fixed remaining) side σ z.1 z.2.1 z.2.2)
      (layerDomain side ×ˢ parameterDomain p₀ (c4StagePack i4 fixed).r_com) := by
  refine (c4StagePack_q1ExplicitSource_contDiffOn_one i4 fixed remaining side σ).congr ?_
  intro z hz
  exact c4StagePack_q1Source_eq_explicit i4 fixed remaining hm side σ hz.1 hz.2
theorem c4StagePack_q1Source_periodic
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (hm : DiplomPhysical.Pullback.Rev15.StrictSideMargin P φm φp)
    (side : Side) (σ : ℝ) {ξ t p : ℝ}
    (hξ : ξ ∈ layerDomain side) (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    let D := c4StagePiecesQ2P2 i4 fixed remaining
    q1Source P φm φp Qm Qp p₀ E D side σ ξ (t + P.T) p =
      q1Source P φm φp Qm Qp p₀ E D side σ ξ t p := by
  have hpT : |p - p₀ (t + P.T)| < (c4StagePack i4 fixed).r_com := by
    simpa only [i4.toSimple.tr.periodic t] using hp
  dsimp only
  rw [c4StagePack_q1Source_eq_explicit i4 fixed remaining hm side σ hξ hpT,
    c4StagePack_q1Source_eq_explicit i4 fixed remaining hm side σ hξ hp]
  exact c4StagePack_q1ExplicitSource_periodic i4 fixed remaining side σ hξ hp
end Rev128SecondOrderBarrier
