import SingularPerturbation.SecondOrder.Rev128SecP1Parts
import SingularPerturbation.SecondOrder.Rev128SecQ0Smooth
import SingularPerturbation.SecondOrder.Rev128SecQ1FreeTail
import SingularPerturbation.SecondOrder.Rev128SecQ2Explicit
import SingularPerturbation.SecondOrder.Rev128SecU1C2

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
open Set Filter MeasureTheory
open scoped Topology ContDiff
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularSideSolver
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.SideJets
open ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {side : Side}
abbrev coefBox (P : EquationData) (E : ℝ) (side : Side) : Set ((ℝ × ℝ × ℝ) × ℝ) :=
  box P.stateLo P.stateHi E (sideDomain P side)
noncomputable def sliceL (t : ℝ) : ((ℝ × ℝ) × ℝ) → ((ℝ × ℝ × ℝ) × ℝ) :=
  fun q => ((q.1.1, (q.1.2, t)), q.2)
noncomputable def sliceLin : ((ℝ × ℝ) × ℝ) →L[ℝ] ((ℝ × ℝ × ℝ) × ℝ) :=
  (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
        (0 : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ))).prod
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)
theorem sliceLin_apply (q : (ℝ × ℝ) × ℝ) :
    sliceLin q = ((q.1.1, (q.1.2, 0)), q.2) := by
  simp only [sliceLin, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply]
  rfl
theorem sliceL_eq_add_const (t : ℝ) :
    sliceL t = fun q : (ℝ × ℝ) × ℝ => (((0 : ℝ), ((0 : ℝ), t)), (0 : ℝ)) + sliceLin q := by
  funext q
  simp only [sliceL, sliceLin_apply, Prod.mk_add_mk, zero_add, add_zero]
theorem sliceL_hasFDerivWithinAt (t : ℝ) (s : Set ((ℝ × ℝ) × ℝ)) (q : (ℝ × ℝ) × ℝ) :
    HasFDerivWithinAt (sliceL t) sliceLin s q := by
  rw [sliceL_eq_add_const]
  exact ((sliceLin.hasFDerivAt (x := q)).const_add _).hasFDerivWithinAt
theorem sliceL_inj (t : ℝ) {q q' : (ℝ × ℝ) × ℝ} (h : sliceL t q = sliceL t q') : q = q' := by
  have h1 : q.1.1 = q'.1.1 := congrArg (fun z => z.1.1) h
  have h2 : q.1.2 = q'.1.2 := congrArg (fun z => z.1.2.1) h
  have h3 : q.2 = q'.2 := congrArg (fun z => z.2) h
  exact Prod.ext (Prod.ext h1 h2) h3
theorem sliceL_preimage_boxT (t : ℝ) :
    {q : (ℝ × ℝ) × ℝ | sliceL t q ∈ coefBox P E side} = boxT P E side t := by
  ext q
  constructor
  · rintro ⟨⟨hu, hd⟩, he⟩
    have hd' : (q.1.2, t) ∈ sideDomain P side := hd
    refine ⟨⟨hu, ?_⟩, he⟩
    have : q.1.2 ∈ {y : ℝ | (y, t) ∈ sideDomain P side} := hd'
    rwa [slice_set_eq_sideInterval (P := P) (side := side) t] at this
  · rintro ⟨⟨hu, hx⟩, he⟩
    have hd : (q.1.2, t) ∈ sideDomain P side := by
      have : q.1.2 ∈ {y : ℝ | (y, t) ∈ sideDomain P side} := by
        rw [slice_set_eq_sideInterval (P := P) (side := side) t]
        exact hx
      exact this
    exact ⟨⟨hu, hd⟩, he⟩
theorem fderivWithin_slice {G : ((ℝ × ℝ × ℝ) × ℝ) → ℝ} {t : ℝ} {q : (ℝ × ℝ) × ℝ}
    (hud : UniqueDiffWithinAt ℝ (boxT P E side t) q)
    (hL : HasFDerivWithinAt (sliceL t) sliceLin (boxT P E side t) q)
    (hG : DifferentiableWithinAt ℝ G (coefBox P E side) (sliceL t q))
    (hmap : MapsTo (sliceL t) (boxT P E side t) (coefBox P E side)) :
    fderivWithin ℝ (fun q => G (sliceL t q)) (boxT P E side t) q
      = (fderivWithin ℝ G (coefBox P E side) (sliceL t q)).comp sliceLin := by
  have hG' : HasFDerivWithinAt G (fderivWithin ℝ G (coefBox P E side) (sliceL t q))
      (coefBox P E side) (sliceL t q) := hG.hasFDerivWithinAt
  exact ((hG'.comp q hL hmap).fderivWithin hud)
theorem direction_slice {G : ((ℝ × ℝ × ℝ) × ℝ) → ℝ} {t : ℝ} {u x e : ℝ} {v : (ℝ × ℝ) × ℝ}
    (hud : UniqueDiffWithinAt ℝ (boxT P E side t) ((u, x), e))
    (hG : DifferentiableWithinAt ℝ G (coefBox P E side) (sliceL t ((u, x), e)))
    (hmap : MapsTo (sliceL t) (boxT P E side t) (coefBox P E side)) :
    direction (boxT P E side t) (fun q => G (sliceL t q)) v ((u, x), e)
      = direction (coefBox P E side) G (sliceLin v) (sliceL t ((u, x), e)) := by
  have h := fderivWithin_slice (P := P) (side := side) (E := E) (G := G) (t := t)
    (q := ((u, x), e)) hud (sliceL_hasFDerivWithinAt t _ _) hG hmap
  simp only [direction, h, ContinuousLinearMap.comp_apply]
noncomputable def base4 (P : EquationData) (φm φp : Field) (D : Pieces) (side : Side)
    (z : ℝ × (ℝ × ℝ)) : (ℝ × ℝ × ℝ) × ℝ :=
  ((outer φm φp side (P.x0 z.2.1) z.2.1 + D.Q0 side z.1 z.2.1 z.2.2,
    (P.x0 z.2.1, z.2.1)), 0)
theorem sliceL_base3 (D : Pieces) (z : ℝ × (ℝ × ℝ)) :
    sliceL z.2.1 (base3 P φm φp D side z.1 z.2.1 z.2.2) = base4 P φm φp D side z := rfl
theorem uniqueDiff_boxT (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ) :
    UniqueDiffOn ℝ (boxT P E side t) :=
  ((uniqueDiffOn_Icc (stateLo_lt_stateHi i)).prod
    (sideInterval_uniqueDiff i.toInputs.h.geometry.interface_inside side t)).prod
    (uniqueDiffOn_Icc i.toInputs.hE)
theorem base3_mem_boxT (i : SecondBarrierInputsSimple P φm φp p₀ E) {D : Pieces} {r : ℝ}
    {z : ℝ × (ℝ × ℝ)} (hQ0 : ∀ s, D.Q0 s = Q0cand P φm φp s)
    (hξ : z.1 ∈ layerDomain side) (hp : |z.2.2 - p₀ z.2.1| < r)
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t) :
    base3 P φm φp D side z.1 z.2.1 z.2.2 ∈ boxT P E side z.2.1 := by
  have hQ : D.Q0 side z.1 z.2.1 z.2.2 = Q0cand P φm φp side z.1 z.2.1 z.2.2 :=
    congrFun (congrFun (congrFun (hQ0 side) z.1) z.2.1) z.2.2
  have ht := htube z.2.1 z.2.2 hp
  have hamp := Q0cand_amp_mem (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
    ht.1 ht.2 hξ
  refine ⟨⟨?_, x0_mem_sideInterval
    (i.toInputs.h.geometry.interface_inside z.2.1)⟩, ⟨le_rfl, i.toInputs.hE.le⟩⟩
  show outer φm φp side (P.x0 z.2.1) z.2.1 + D.Q0 side z.1 z.2.1 z.2.2 ∈ Icc P.stateLo P.stateHi
  rw [hQ]
  exact ⟨hamp.1.le, hamp.2.le⟩
theorem base4_contDiffOn_one (i : SecondBarrierInputsSimple P φm φp p₀ E) {D : Pieces} {r : ℝ}
    (hQ0c : FamilyClass (layerDomain side) p₀ r (D.Q0 side)) :
    ContDiffOn ℝ 1 (base4 P φm φp D side)
      (layerDomain side ×ˢ parameterDomain p₀ r) := by
  have hproj : ContDiff ℝ 3 (fun z : ℝ × (ℝ × ℝ) => z.2.1) := by fun_prop
  have hu : ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) => outer φm φp side (P.x0 z.2.1) z.2.1)
      (layerDomain side ×ˢ parameterDomain p₀ r) :=
    (((outer_trace_contDiff i side).comp hproj)).contDiffOn.of_le (by norm_num)
  have hq : ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) => D.Q0 side z.1 z.2.1 z.2.2)
      (layerDomain side ×ˢ parameterDomain p₀ r) := hQ0c.joint_c1
  have hx : ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) => P.x0 z.2.1)
      (layerDomain side ×ˢ parameterDomain p₀ r) :=
    ((i.toInputs.hx.comp hproj)).contDiffOn.of_le (by norm_num)
  have ht : ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) => z.2.1)
      (layerDomain side ×ˢ parameterDomain p₀ r) := by fun_prop
  have h1 : ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) =>
      (outer φm φp side (P.x0 z.2.1) z.2.1 + D.Q0 side z.1 z.2.1 z.2.2, (P.x0 z.2.1, z.2.1)))
      (layerDomain side ×ˢ parameterDomain p₀ r) :=
    (hu.add hq).prodMk (hx.prodMk ht)
  have h2 : ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) =>
      ((outer φm φp side (P.x0 z.2.1) z.2.1 + D.Q0 side z.1 z.2.1 z.2.2,
        (P.x0 z.2.1, z.2.1)), (0 : ℝ)))
      (layerDomain side ×ˢ parameterDomain p₀ r) :=
    h1.prodMk contDiffOn_const
  exact h2
theorem base4_mem (i : SecondBarrierInputsSimple P φm φp p₀ E) {D : Pieces} {r : ℝ}
    {z : ℝ × (ℝ × ℝ)} (hQ0 : ∀ s, D.Q0 s = Q0cand P φm φp s)
    (hξ : z.1 ∈ layerDomain side) (hp : |z.2.2 - p₀ z.2.1| < r)
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t) :
    base4 P φm φp D side z ∈ coefBox P E side := by
  have h := base3_mem_boxT (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    (side := side) (D := D) (r := r) i hQ0 hξ hp htube
  have h' : base3 P φm φp D side z.1 z.2.1 z.2.2
      ∈ {q : (ℝ × ℝ) × ℝ | sliceL z.2.1 q ∈ coefBox P E side} := by
    rw [sliceL_preimage_boxT (P := P) (E := E) (side := side) (t := z.2.1)]
    exact h
  exact h'
theorem contDiffOn_dir4 {g : ((ℝ × ℝ × ℝ) × ℝ) → ℝ} {v : (ℝ × ℝ × ℝ) × ℝ} {D : Pieces} {r : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hG : ContDiffOn ℝ 2 g (coefBox P E side))
    (hQ0 : ∀ s, D.Q0 s = Q0cand P φm φp s)
    (hQ0c : FamilyClass (layerDomain side) p₀ r (D.Q0 side))
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t) :
    ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) =>
      direction (coefBox P E side) g v (base4 P φm φp D side z))
      (layerDomain side ×ˢ parameterDomain p₀ r) := by
  have hlr : P.stateLo < P.stateHi := stateLo_lt_stateHi i
  have hud : UniqueDiffOn ℝ (coefBox P E side) :=
    ((uniqueDiffOn_Icc hlr).prod (uniqueDiff_sideDomain i side)).prod
      (uniqueDiffOn_Icc i.toInputs.hE)
  have hdir : ContDiffOn ℝ 1 (direction (coefBox P E side) g v)
      (coefBox P E side) := direction_smooth hud hG v
  exact hdir.comp (base4_contDiffOn_one (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      (side := side) (D := D) (r := r) i hQ0c)
    (fun z hz => base4_mem (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
      (D := D) (r := r) i hQ0 hz.1 hz.2 htube)
theorem sideA_contDiffOn_two (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 2 (full (sideA P side)) (coefBox P E side) := by
  cases side with
  | minus => exact (i.hAm4).of_le (by norm_num)
  | plus => exact (i.hAp4).of_le (by norm_num)
theorem sideF_contDiffOn_two (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 2 (full (sideF P side)) (coefBox P E side) := by
  cases side with
  | minus => exact (i.hfm3).of_le (by norm_num)
  | plus => exact (i.hfp3).of_le (by norm_num)
theorem sideA_contDiffOn_three (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 3 (full (sideA P side)) (coefBox P E side) := by
  cases side with
  | minus => exact (i.hAm4).of_le (by norm_num)
  | plus => exact (i.hAp4).of_le (by norm_num)
theorem sliceL_mapsTo (t : ℝ) :
    MapsTo (sliceL t) (boxT P E side t) (coefBox P E side) := by
  intro q hq
  show q ∈ {q : (ℝ × ℝ) × ℝ | sliceL t q ∈ coefBox P E side}
  rw [sliceL_preimage_boxT (P := P) (E := E) (side := side) (t := t)]
  exact hq
theorem dir3_eq_dir4 {t : ℝ} {q : (ℝ × ℝ) × ℝ} {v : (ℝ × ℝ) × ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : q ∈ boxT P E side t)
    (hA2 : ContDiffOn ℝ 2 (full (sideA P side)) (coefBox P E side)) :
    direction (boxT P E side t) (asl P side t) v q
      = direction (coefBox P E side) (full (sideA P side)) (sliceLin v) (sliceL t q) := by
  have hmem := sliceL_mapsTo (P := P) (E := E) (side := side) t hq
  have hdiff : DifferentiableWithinAt ℝ (full (sideA P side)) (coefBox P E side) (sliceL t q) :=
    (hA2.differentiableOn (by norm_num)) _ hmem
  have hud : UniqueDiffWithinAt ℝ (boxT P E side t) q :=
    (uniqueDiff_boxT i side t).uniqueDiffWithinAt hq
  exact direction_slice (P := P) (E := E) (side := side) (G := full (sideA P side))
    (t := t) (v := v) hud hdiff (sliceL_mapsTo (P := P) (E := E) (side := side) t)
theorem fdir3_eq_dir4 {t : ℝ} {q : (ℝ × ℝ) × ℝ} {v : (ℝ × ℝ) × ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : q ∈ boxT P E side t)
    (hF2 : ContDiffOn ℝ 2 (full (sideF P side)) (coefBox P E side)) :
    direction (boxT P E side t) (fsl P side t) v q
      = direction (coefBox P E side) (full (sideF P side)) (sliceLin v) (sliceL t q) := by
  have hmem := sliceL_mapsTo (P := P) (E := E) (side := side) t hq
  have hdiff : DifferentiableWithinAt ℝ (full (sideF P side)) (coefBox P E side) (sliceL t q) :=
    (hF2.differentiableOn (by norm_num)) _ hmem
  have hud : UniqueDiffWithinAt ℝ (boxT P E side t) q :=
    (uniqueDiff_boxT i side t).uniqueDiffWithinAt hq
  exact direction_slice (P := P) (E := E) (side := side) (G := full (sideF P side))
    (t := t) (v := v) hud hdiff (sliceL_mapsTo (P := P) (E := E) (side := side) t)
theorem dirc_eq_dir4 {D : Pieces} {r : ℝ} {z : ℝ × (ℝ × ℝ)} {v : (ℝ × ℝ) × ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (hQ0 : ∀ s, D.Q0 s = Q0cand P φm φp s)
    (hξ : z.1 ∈ layerDomain side) (hp : |z.2.2 - p₀ z.2.1| < r)
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t) :
    direction (boxT P E side z.2.1) (asl P side z.2.1) v (base3 P φm φp D side z.1 z.2.1 z.2.2)
      = direction (coefBox P E side) (full (sideA P side)) (sliceLin v)
          (base4 P φm φp D side z) := by
  have hq := base3_mem_boxT (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    (side := side) (D := D) (r := r) i hQ0 hξ hp htube
  have h := dir3_eq_dir4 (P := P) (E := E) (side := side) (t := z.2.1) (q := _) (v := v) i hq
    (sideA_contDiffOn_two (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i)
  rwa [sliceL_base3] at h
theorem fdirc_eq_dir4 {D : Pieces} {r : ℝ} {z : ℝ × (ℝ × ℝ)} {v : (ℝ × ℝ) × ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (hQ0 : ∀ s, D.Q0 s = Q0cand P φm φp s)
    (hξ : z.1 ∈ layerDomain side) (hp : |z.2.2 - p₀ z.2.1| < r)
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t) :
    direction (boxT P E side z.2.1) (fsl P side z.2.1) v (base3 P φm φp D side z.1 z.2.1 z.2.2)
      = direction (coefBox P E side) (full (sideF P side)) (sliceLin v)
          (base4 P φm φp D side z) := by
  have hq := base3_mem_boxT (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    (side := side) (D := D) (r := r) i hQ0 hξ hp htube
  have h := fdir3_eq_dir4 (P := P) (E := E) (side := side) (t := z.2.1) (q := _) (v := v) i hq
    (sideF_contDiffOn_two (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i)
  rwa [sliceL_base3] at h
theorem dirc2_eq_dir4 {D : Pieces} {r : ℝ} {z : ℝ × (ℝ × ℝ)} {v1 v2 : (ℝ × ℝ) × ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (hQ0 : ∀ s, D.Q0 s = Q0cand P φm φp s)
    (hξ : z.1 ∈ layerDomain side) (hp : |z.2.2 - p₀ z.2.1| < r)
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t) :
    direction (boxT P E side z.2.1) (direction (boxT P E side z.2.1) (asl P side z.2.1) v1) v2
        (base3 P φm φp D side z.1 z.2.1 z.2.2)
      = direction (coefBox P E side)
          (direction (coefBox P E side) (full (sideA P side)) (sliceLin v1)) (sliceLin v2)
          (base4 P φm φp D side z) := by
  have hmem := base3_mem_boxT (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    (side := side) (D := D) (r := r) i hQ0 hξ hp htube
  have hud := (uniqueDiff_boxT i side z.2.1).uniqueDiffWithinAt hmem
  have hb4 := base4_mem (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (D := D) (r := r) i hQ0 hξ hp htube
  have hA2 := sideA_contDiffOn_two (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    (side := side) i
  have hA3 := sideA_contDiffOn_three (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    (side := side) i
  have hudK : UniqueDiffOn ℝ (coefBox P E side) :=
    ((uniqueDiffOn_Icc (stateLo_lt_stateHi i)).prod (uniqueDiff_sideDomain i side)).prod
      (uniqueDiffOn_Icc i.toInputs.hE)
  have hdir2 : ContDiffOn ℝ 2 (direction (coefBox P E side) (full (sideA P side)) (sliceLin v1))
      (coefBox P E side) := direction_smooth hudK hA3 (sliceLin v1)
  have hG : DifferentiableWithinAt ℝ
      (direction (coefBox P E side) (full (sideA P side)) (sliceLin v1)) (coefBox P E side)
      (sliceL z.2.1 (base3 P φm φp D side z.1 z.2.1 z.2.2)) := by
    rw [sliceL_base3]
    exact (hdir2.differentiableOn (by norm_num)) _ hb4
  have h := direction_slice (P := P) (E := E) (side := side)
    (G := direction (coefBox P E side) (full (sideA P side)) (sliceLin v1)) (t := z.2.1) (v := v2)
    hud hG (sliceL_mapsTo (P := P) (E := E) (side := side) z.2.1)
  have hEq : ∀ q ∈ boxT P E side z.2.1,
      direction (boxT P E side z.2.1) (asl P side z.2.1) v1 q
        = direction (coefBox P E side) (full (sideA P side)) (sliceLin v1) (sliceL z.2.1 q) :=
    fun q hq => dir3_eq_dir4 (P := P) (E := E) (side := side) (t := z.2.1) (q := q) (v := v1)
      i hq hA2
  have hclm := fderivWithin_congr' (𝕜 := ℝ)
    (s := boxT P E side z.2.1)
    (f₁ := fun q => direction (boxT P E side z.2.1) (asl P side z.2.1) v1 q)
    (f := fun q => direction (coefBox P E side) (full (sideA P side)) (sliceLin v1) (sliceL z.2.1 q))
    hEq hmem
  have hcongr : direction (boxT P E side z.2.1)
      (fun q => direction (boxT P E side z.2.1) (asl P side z.2.1) v1 q) v2
        (base3 P φm φp D side z.1 z.2.1 z.2.2)
      = direction (boxT P E side z.2.1)
        (fun q => direction (coefBox P E side) (full (sideA P side)) (sliceLin v1) (sliceL z.2.1 q))
        v2 (base3 P φm φp D side z.1 z.2.1 z.2.2) := by
    have hval := congrArg (fun L : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ => L v2) hclm
    simpa only [direction] using hval
  rw [hcongr]
  exact h
abbrev parDom (J : Set ℝ) (p₀ : ℝ → ℝ) (r : ℝ) : Set (ℝ × (ℝ × ℝ)) :=
  J ×ˢ parameterDomain p₀ r
theorem parDom_mem {J : Set ℝ} {r : ℝ} {z : ℝ × (ℝ × ℝ)} (hz : z ∈ parDom J p₀ r) :
    z.1 ∈ J ∧ |z.2.2 - p₀ z.2.1| < r := ⟨hz.1, hz.2⟩
noncomputable def A0f (P : EquationData) (φm φp : Field) (D : Pieces) (side : Side)
    (z : ℝ × (ℝ × ℝ)) : ℝ :=
  asl P side z.2.1 (base3 P φm φp D side z.1 z.2.1 z.2.2)
noncomputable def A02f (P : EquationData) (φm φp : Field) (D : Pieces) (side : Side)
    (E : ℝ) : ℝ × (ℝ × ℝ) → ℝ :=
  fun z => dirc P E side z.2.1 (asl P side z.2.1) ((1, 0), 0)
    (base3 P φm φp D side z.1 z.2.1 z.2.2)
noncomputable def A12f (P : EquationData) (φm φp : Field) (D : Pieces) (side : Side)
    (E : ℝ) : ℝ × (ℝ × ℝ) → ℝ :=
  fun z => dirc P E side z.2.1 (asl P side z.2.1) ((0, 1), 0)
    (base3 P φm φp D side z.1 z.2.1 z.2.2)
noncomputable def Ae2f (P : EquationData) (φm φp : Field) (D : Pieces) (side : Side)
    (E : ℝ) : ℝ × (ℝ × ℝ) → ℝ :=
  fun z => dirc P E side z.2.1 (asl P side z.2.1) ((0, 0), 1)
    (base3 P φm φp D side z.1 z.2.1 z.2.2)
noncomputable def A22f (P : EquationData) (φm φp : Field) (D : Pieces) (side : Side) (E : ℝ)
    (v1 v2 : (ℝ × ℝ) × ℝ) : ℝ × (ℝ × ℝ) → ℝ :=
  fun z => dirc P E side z.2.1 (dirc P E side z.2.1 (asl P side z.2.1) v1) v2
    (base3 P φm φp D side z.1 z.2.1 z.2.2)
noncomputable def fu2f (P : EquationData) (φm φp : Field) (D : Pieces) (side : Side)
    (E : ℝ) : ℝ × (ℝ × ℝ) → ℝ :=
  fun z => fdirc P E side z.2.1 ((1, 0), 0) (base3 P φm φp D side z.1 z.2.1 z.2.2)
noncomputable def fx2f (P : EquationData) (φm φp : Field) (D : Pieces) (side : Side)
    (E : ℝ) : ℝ × (ℝ × ℝ) → ℝ :=
  fun z => fdirc P E side z.2.1 ((0, 1), 0) (base3 P φm φp D side z.1 z.2.1 z.2.2)
noncomputable def fe2f (P : EquationData) (φm φp : Field) (D : Pieces) (side : Side)
    (E : ℝ) : ℝ × (ℝ × ℝ) → ℝ :=
  fun z => fdirc P E side z.2.1 ((0, 0), 1) (base3 P φm φp D side z.1 z.2.1 z.2.2)
noncomputable def Abarf (P : EquationData) (φm φp : Field) (side : Side) :
    ℝ × (ℝ × ℝ) → ℝ :=
  fun z => full (sideA P side) (traceBoxCurve P (outer φm φp side) z.2.1)
noncomputable def Abaruf (P : EquationData) (φm φp : Field) (side : Side) (E : ℝ) :
    ℝ × (ℝ × ℝ) → ℝ :=
  fun z => direction (coefBox P E side) (full (sideA P side)) ((1, 0, 0), 0)
    (traceBoxCurve P (outer φm φp side) z.2.1)
noncomputable def Abarxf (P : EquationData) (φm φp : Field) (side : Side) (E : ℝ) :
    ℝ × (ℝ × ℝ) → ℝ :=
  fun z => direction (coefBox P E side) (full (sideA P side)) ((0, 1, 0), 0)
    (traceBoxCurve P (outer φm φp side) z.2.1)
noncomputable def Abaref (P : EquationData) (φm φp : Field) (side : Side) (E : ℝ) :
    ℝ × (ℝ × ℝ) → ℝ :=
  fun z => direction (coefBox P E side) (full (sideA P side)) ((0, 0, 0), 1)
    (traceBoxCurve P (outer φm φp side) z.2.1)
noncomputable def fbaruf (P : EquationData) (φm φp : Field) (side : Side) (E : ℝ) :
    ℝ × (ℝ × ℝ) → ℝ :=
  fun z => direction (coefBox P E side) (full (sideF P side)) ((1, 0, 0), 0)
    (traceBoxCurve P (outer φm φp side) z.2.1)
noncomputable def fbarxf (P : EquationData) (φm φp : Field) (side : Side) (E : ℝ) :
    ℝ × (ℝ × ℝ) → ℝ :=
  fun z => direction (coefBox P E side) (full (sideF P side)) ((0, 1, 0), 0)
    (traceBoxCurve P (outer φm φp side) z.2.1)
noncomputable def fbaref (P : EquationData) (φm φp : Field) (side : Side) (E : ℝ) :
    ℝ × (ℝ × ℝ) → ℝ :=
  fun z => direction (coefBox P E side) (full (sideF P side)) ((0, 0, 0), 1)
    (traceBoxCurve P (outer φm φp side) z.2.1)
noncomputable def hTrace (P : EquationData) (φm φp : Field) (side : Side) : ℝ → ℝ :=
  fun t => traceS (sideA P side) (sideF P side) P.x0 (outer φm φp side) t
noncomputable def wTrace (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side) : ℝ → ℝ :=
  fun t => regular1 P φm φp E side (P.x0 t) t
noncomputable def vTrace (P : EquationData) (D : Pieces) (side : Side) : ℝ → ℝ :=
  fun t => D.outer2 side (P.x0 t) t
noncomputable def tauTrace (P : EquationData) (φm φp : Field) (side : Side) : ℝ → ℝ :=
  fun t => direction (sideDomain P side) (Function.uncurry (outer φm φp side)) (0, 1) (P.x0 t, t)
noncomputable def jTrace (P : EquationData) (φm φp : Field) (side : Side) : ℝ → ℝ :=
  fun t => sideDx2 P side (outer φm φp side) t (P.x0 t)
noncomputable def zTrace (P : EquationData) (φm φp : Field) (side : Side) (E : ℝ) : ℝ → ℝ :=
  fun t => sideDx P side (regular1 P φm φp E side) t (P.x0 t)
noncomputable def Phif (D : Pieces) (side : Side) : ℝ × (ℝ × ℝ) → ℝ :=
  fun z => familyXi (layerDomain side) (D.Q0 side) z.1 z.2.1 z.2.2
noncomputable def Q1f (D : Pieces) (side : Side) : ℝ × (ℝ × ℝ) → ℝ :=
  fun z => D.Q1 side z.1 z.2.1 z.2.2
noncomputable def Q1xif (D : Pieces) (side : Side) : ℝ × (ℝ × ℝ) → ℝ :=
  fun z => familyXi (layerDomain side) (D.Q1 side) z.1 z.2.1 z.2.2
noncomputable def Q0tf (D : Pieces) (side : Side) : ℝ × (ℝ × ℝ) → ℝ :=
  fun z => familyT (D.Q0 side) z.1 z.2.1 z.2.2
noncomputable def Q0pf (D : Pieces) (side : Side) : ℝ × (ℝ × ℝ) → ℝ :=
  fun z => familyP (D.Q0 side) z.1 z.2.1 z.2.2
theorem contDiffOn_full_base4 {G : Coeff} {D : Pieces} {r : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hG : ContDiffOn ℝ 1 (full G) (coefBox P E side))
    (hQ0 : ∀ s, D.Q0 s = Q0cand P φm φp s)
    (hQ0c : FamilyClass (layerDomain side) p₀ r (D.Q0 side))
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t) :
    ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) => full G (base4 P φm φp D side z))
      (parDom (layerDomain side) p₀ r) :=
  hG.comp (base4_contDiffOn_one (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      (side := side) (D := D) (r := r) i hQ0c)
    (fun _ hz => base4_mem (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
      (D := D) (r := r) i hQ0 (parDom_mem hz).1 (parDom_mem hz).2 htube)
theorem contDiffOn_traceDir {G : Coeff} {v : (ℝ × ℝ × ℝ) × ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hG : ContDiffOn ℝ 2 (full G) (coefBox P E side)) :
    ContDiffOn ℝ 1 (fun t : ℝ =>
      direction (coefBox P E side) (full G) v (traceBoxCurve P (outer φm φp side) t)) univ := by
  have hlr : P.stateLo < P.stateHi := stateLo_lt_stateHi i
  have hud : UniqueDiffOn ℝ (coefBox P E side) :=
    ((uniqueDiffOn_Icc hlr).prod (uniqueDiff_sideDomain i side)).prod
      (uniqueDiffOn_Icc i.toInputs.hE)
  have hdir : ContDiffOn ℝ 1 (direction (coefBox P E side) (full G) v) (coefBox P E side) :=
    direction_smooth hud hG v
  have hcurve : ContDiffOn ℝ 1 (fun t : ℝ => traceBoxCurve P (outer φm φp side) t) univ :=
    (traceBoxCurve_contDiff (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i side).contDiffOn.of_le
      (by norm_num)
  have hmap : MapsTo (fun t : ℝ => traceBoxCurve P (outer φm φp side) t) univ (coefBox P E side) := by
    cases side with
    | minus => exact traceBoxCurve_mapsTo_minus (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
    | plus => exact traceBoxCurve_mapsTo_plus (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  exact hdir.comp hcurve hmap
theorem contDiffOn_traceFull {G : Coeff} (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hG : ContDiffOn ℝ 1 (full G) (coefBox P E side)) :
    ContDiffOn ℝ 1 (fun t : ℝ => full G (traceBoxCurve P (outer φm φp side) t)) univ := by
  have hcurve : ContDiffOn ℝ 1 (fun t : ℝ => traceBoxCurve P (outer φm φp side) t) univ :=
    (traceBoxCurve_contDiff (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i side).contDiffOn.of_le
      (by norm_num)
  have hmap : MapsTo (fun t : ℝ => traceBoxCurve P (outer φm φp side) t) univ (coefBox P E side) := by
    cases side with
    | minus => exact traceBoxCurve_mapsTo_minus (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
    | plus => exact traceBoxCurve_mapsTo_plus (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  exact hG.comp hcurve hmap
theorem contDiffOn_tlift {J : Set ℝ} {r : ℝ} {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) => g z.2.1) (parDom J p₀ r) :=
  hg.contDiffOn.comp (by fun_prop) (fun z _ => mem_univ _)
theorem contDiffOn_A0f {D : Pieces} {r : ℝ} (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hQ0 : ∀ s, D.Q0 s = Q0cand P φm φp s)
    (hQ0c : FamilyClass (layerDomain side) p₀ r (D.Q0 side))
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t) :
    ContDiffOn ℝ 1 (A0f P φm φp D side) (parDom (layerDomain side) p₀ r) :=
  (contDiffOn_full_base4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
      (G := sideA P side) (D := D) (r := r) i
      ((sideA_contDiffOn_two (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i).of_le
        (by norm_num)) hQ0 hQ0c htube).congr
    (fun z _ => rfl)
theorem contDiffOn_A02f {D : Pieces} {r : ℝ} (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hQ0 : ∀ s, D.Q0 s = Q0cand P φm φp s)
    (hQ0c : FamilyClass (layerDomain side) p₀ r (D.Q0 side))
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t) :
    ContDiffOn ℝ 1 (A02f P φm φp D side E) (parDom (layerDomain side) p₀ r) :=
  (contDiffOn_dir4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
      (g := full (sideA P side)) (v := ((1, 0, 0), 0)) (D := D) (r := r) i
      (sideA_contDiffOn_two (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i)
      hQ0 hQ0c htube).congr
    (fun _ hz =>
        (dirc_eq_dir4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
          (D := D) (r := r) (v := ((1, 0), 0)) i hQ0 (parDom_mem hz).1 (parDom_mem hz).2 htube))
theorem contDiffOn_A12f {D : Pieces} {r : ℝ} (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hQ0 : ∀ s, D.Q0 s = Q0cand P φm φp s)
    (hQ0c : FamilyClass (layerDomain side) p₀ r (D.Q0 side))
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t) :
    ContDiffOn ℝ 1 (A12f P φm φp D side E) (parDom (layerDomain side) p₀ r) :=
  (contDiffOn_dir4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
      (g := full (sideA P side)) (v := ((0, 1, 0), 0)) (D := D) (r := r) i
      (sideA_contDiffOn_two (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i)
      hQ0 hQ0c htube).congr
    (fun _ hz =>
        (dirc_eq_dir4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
          (D := D) (r := r) (v := ((0, 1), 0)) i hQ0 (parDom_mem hz).1 (parDom_mem hz).2 htube))
theorem contDiffOn_Ae2f {D : Pieces} {r : ℝ} (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hQ0 : ∀ s, D.Q0 s = Q0cand P φm φp s)
    (hQ0c : FamilyClass (layerDomain side) p₀ r (D.Q0 side))
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t) :
    ContDiffOn ℝ 1 (Ae2f P φm φp D side E) (parDom (layerDomain side) p₀ r) :=
  (contDiffOn_dir4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
      (g := full (sideA P side)) (v := ((0, 0, 0), 1)) (D := D) (r := r) i
      (sideA_contDiffOn_two (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i)
      hQ0 hQ0c htube).congr
    (fun _ hz =>
        (dirc_eq_dir4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
          (D := D) (r := r) (v := ((0, 0), 1)) i hQ0 (parDom_mem hz).1 (parDom_mem hz).2 htube))
theorem contDiffOn_A22f {D : Pieces} {r : ℝ} (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hQ0 : ∀ s, D.Q0 s = Q0cand P φm φp s)
    (hQ0c : FamilyClass (layerDomain side) p₀ r (D.Q0 side))
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t)
    (v1 v2 : (ℝ × ℝ) × ℝ) :
    ContDiffOn ℝ 1 (A22f P φm φp D side E v1 v2) (parDom (layerDomain side) p₀ r) := by
  have hlr : P.stateLo < P.stateHi := stateLo_lt_stateHi i
  have hudK : UniqueDiffOn ℝ (coefBox P E side) :=
    ((uniqueDiffOn_Icc hlr).prod (uniqueDiff_sideDomain i side)).prod
      (uniqueDiffOn_Icc i.toInputs.hE)
  have hdir2 : ContDiffOn ℝ 2 (direction (coefBox P E side) (full (sideA P side)) (sliceLin v1))
      (coefBox P E side) :=
    direction_smooth hudK
      (sideA_contDiffOn_three (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i)
      (sliceLin v1)
  exact (contDiffOn_dir4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
      (g := direction (coefBox P E side) (full (sideA P side)) (sliceLin v1))
      (v := sliceLin v2) (D := D) (r := r) i hdir2 hQ0 hQ0c htube).congr
    (fun _ hz =>
        (dirc2_eq_dir4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
          (D := D) (r := r) (v1 := v1) (v2 := v2) i hQ0 (parDom_mem hz).1 (parDom_mem hz).2 htube))
theorem contDiffOn_fu2f {D : Pieces} {r : ℝ} (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hQ0 : ∀ s, D.Q0 s = Q0cand P φm φp s)
    (hQ0c : FamilyClass (layerDomain side) p₀ r (D.Q0 side))
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t) :
    ContDiffOn ℝ 1 (fu2f P φm φp D side E) (parDom (layerDomain side) p₀ r) :=
  (contDiffOn_dir4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
      (g := full (sideF P side)) (v := ((1, 0, 0), 0)) (D := D) (r := r) i
      (sideF_contDiffOn_two (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i)
      hQ0 hQ0c htube).congr
    (fun _ hz =>
        (fdirc_eq_dir4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
          (D := D) (r := r) (v := ((1, 0), 0)) i hQ0 (parDom_mem hz).1 (parDom_mem hz).2 htube))
theorem contDiffOn_fx2f {D : Pieces} {r : ℝ} (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hQ0 : ∀ s, D.Q0 s = Q0cand P φm φp s)
    (hQ0c : FamilyClass (layerDomain side) p₀ r (D.Q0 side))
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t) :
    ContDiffOn ℝ 1 (fx2f P φm φp D side E) (parDom (layerDomain side) p₀ r) :=
  (contDiffOn_dir4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
      (g := full (sideF P side)) (v := ((0, 1, 0), 0)) (D := D) (r := r) i
      (sideF_contDiffOn_two (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i)
      hQ0 hQ0c htube).congr
    (fun _ hz =>
        (fdirc_eq_dir4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
          (D := D) (r := r) (v := ((0, 1), 0)) i hQ0 (parDom_mem hz).1 (parDom_mem hz).2 htube))
theorem contDiffOn_fe2f {D : Pieces} {r : ℝ} (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hQ0 : ∀ s, D.Q0 s = Q0cand P φm φp s)
    (hQ0c : FamilyClass (layerDomain side) p₀ r (D.Q0 side))
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t) :
    ContDiffOn ℝ 1 (fe2f P φm φp D side E) (parDom (layerDomain side) p₀ r) :=
  (contDiffOn_dir4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
      (g := full (sideF P side)) (v := ((0, 0, 0), 1)) (D := D) (r := r) i
      (sideF_contDiffOn_two (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i)
      hQ0 hQ0c htube).congr
    (fun _ hz =>
        (fdirc_eq_dir4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
          (D := D) (r := r) (v := ((0, 0), 1)) i hQ0 (parDom_mem hz).1 (parDom_mem hz).2 htube))
theorem iface_eq_dir4 {t : ℝ} {v : (ℝ × ℝ) × ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    direction (boxT P E side t) (asl P side t) v (ifaceBox P φm φp side t)
      = direction (coefBox P E side) (full (sideA P side)) (sliceLin v)
          (traceBoxCurve P (outer φm φp side) t) := by
  have hq : ifaceBox P φm φp side t ∈ boxT P E side t := ifaceBox_mem_boxT (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) (side := side) i t
  have h := dir3_eq_dir4 (P := P) (E := E) (side := side) (t := t) (q := _) (v := v) i hq
    (sideA_contDiffOn_two (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i)
  rwa [show sliceL t (ifaceBox P φm φp side t) = traceBoxCurve P (outer φm φp side) t from rfl] at h
theorem contDiffOn_Abarf {r : ℝ} (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiffOn ℝ 1 (Abarf P φm φp side) (parDom (layerDomain side) p₀ r) :=
  (contDiffOn_traceFull (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
      (G := sideA P side) i
      ((sideA_contDiffOn_two (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i).of_le
        (by norm_num))).comp (by fun_prop) (fun z _ => mem_univ _)
theorem contDiffOn_Abaruf {r : ℝ} (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiffOn ℝ 1 (Abaruf P φm φp side E) (parDom (layerDomain side) p₀ r) :=
  (contDiffOn_traceDir (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
      (G := sideA P side) (v := ((1, 0, 0), 0)) i
      (sideA_contDiffOn_two (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i)).comp
    (by fun_prop) (fun z _ => mem_univ _)
theorem contDiffOn_Abarxf {r : ℝ} (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiffOn ℝ 1 (Abarxf P φm φp side E) (parDom (layerDomain side) p₀ r) :=
  (contDiffOn_traceDir (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
      (G := sideA P side) (v := ((0, 1, 0), 0)) i
      (sideA_contDiffOn_two (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i)).comp
    (by fun_prop) (fun z _ => mem_univ _)
theorem contDiffOn_Abaref {r : ℝ} (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiffOn ℝ 1 (Abaref P φm φp side E) (parDom (layerDomain side) p₀ r) :=
  (contDiffOn_traceDir (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
      (G := sideA P side) (v := ((0, 0, 0), 1)) i
      (sideA_contDiffOn_two (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i)).comp
    (by fun_prop) (fun z _ => mem_univ _)
theorem contDiffOn_fbaruf {r : ℝ} (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiffOn ℝ 1 (fbaruf P φm φp side E) (parDom (layerDomain side) p₀ r) :=
  (contDiffOn_traceDir (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
      (G := sideF P side) (v := ((1, 0, 0), 0)) i
      (sideF_contDiffOn_two (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i)).comp
    (by fun_prop) (fun z _ => mem_univ _)
theorem contDiffOn_fbarxf {r : ℝ} (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiffOn ℝ 1 (fbarxf P φm φp side E) (parDom (layerDomain side) p₀ r) :=
  (contDiffOn_traceDir (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
      (G := sideF P side) (v := ((0, 1, 0), 0)) i
      (sideF_contDiffOn_two (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i)).comp
    (by fun_prop) (fun z _ => mem_univ _)
theorem contDiffOn_fbaref {r : ℝ} (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiffOn ℝ 1 (fbaref P φm φp side E) (parDom (layerDomain side) p₀ r) :=
  (contDiffOn_traceDir (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
      (G := sideF P side) (v := ((0, 0, 0), 1)) i
      (sideF_contDiffOn_two (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i)).comp
    (by fun_prop) (fun z _ => mem_univ _)
theorem hTrace_eq (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ) :
    hTrace P φm φp side t = sideDx P side (outer φm φp side) t (P.x0 t) := by
  have h := sideDx_eq_slope (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (t := t) i
  simp only [hTrace, traceS] at h ⊢
  rw [h]
theorem contDiff_hTrace (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiff ℝ 1 (hTrace P φm φp side) := by
  cases side with
  | minus => exact (traceS_contDiff_minus (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i).of_le (by norm_num)
  | plus => exact (traceS_contDiff_plus (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i).of_le (by norm_num)
theorem contDiff_wTrace (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiff ℝ 1 (wTrace P φm φp E side) := by
  cases side with
  | minus =>
    have h : wTrace P φm φp E .minus = fun t => Vm P E φm t := by
      funext t; rfl
    rw [h]
    exact (Vm_contDiff_two (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i).of_le (by norm_num)
  | plus =>
    have h : wTrace P φm φp E .plus = fun t => Vp P E φp t := by
      funext t; rfl
    rw [h]
    exact (Vp_contDiff_two (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i).of_le (by norm_num)
theorem contDiff_vTrace (i : SecondBarrierInputsSimple P φm φp p₀ E) {D : Pieces}
    (hO : ContDiffOn ℝ 1 (Function.uncurry (D.outer2 side)) (sideDomain P side)) :
    ContDiff ℝ 1 (vTrace P D side) := by
  have hc : ContDiff ℝ 1 (fun t : ℝ => (P.x0 t, t)) :=
    (i.toInputs.hx.of_le (by norm_num)).prodMk contDiff_id
  have hmem : ∀ t : ℝ, (P.x0 t, t) ∈ sideDomain P side := by
    intro t
    cases side with
    | minus => exact interface_mem_left i t
    | plus => exact interface_mem_right i t
  exact hO.comp_contDiff hc hmem
theorem tauTrace_eq (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ) :
    tauTrace P φm φp side t
      = deriv (fun σ => outer φm φp side (P.x0 σ) σ) t
        - deriv P.x0 t * sideDx P side (outer φm φp side) t (P.x0 t) := by
  have h := (trace_deriv_eq (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    (F := outer φm φp side) (side := side) (t := t) i
    ((outer_contDiffOn_three i side).of_le (by norm_num))).deriv
  simp only [directionT] at h
  simp only [tauTrace]
  linarith
theorem contDiff_tauTrace (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiff ℝ 1 (tauTrace P φm φp side) := by
  have hrepr : tauTrace P φm φp side = fun t => deriv (fun σ => outer φm φp side (P.x0 σ) σ) t
      - deriv P.x0 t * sideDx P side (outer φm φp side) t (P.x0 t) := by
    funext t; exact tauTrace_eq (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t
  rw [hrepr]
  have htr : ContDiff ℝ 1 (fun t => deriv (fun σ => outer φm φp side (P.x0 σ) σ) t) :=
    ((outer_trace_contDiff (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i side).deriv'
      (n := 2)).of_le (by norm_num)
  have hc : ContDiff ℝ 1 (fun t => deriv P.x0 t) :=
    ((i.toInputs.hx.deriv' (n := 2)).of_le (by norm_num))
  have hh : ContDiff ℝ 1 (hTrace P φm φp side) :=
    contDiff_hTrace (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  have hfun : (fun t => deriv (fun σ => outer φm φp side (P.x0 σ) σ) t
        - deriv P.x0 t * sideDx P side (outer φm φp side) t (P.x0 t))
      = fun t => deriv (fun σ => outer φm φp side (P.x0 σ) σ) t - deriv P.x0 t * hTrace P φm φp side t := by
    funext t
    rw [hTrace_eq (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t]
  rw [hfun]
  exact htr.sub (hc.mul hh)
theorem Abarf_ne (i : SecondBarrierInputsSimple P φm φp p₀ E) (z : ℝ × (ℝ × ℝ)) :
    Abarf P φm φp side z ≠ 0 := by
  have h : Abarf P φm φp side z
      = sideA P side (outer φm φp side (P.x0 z.2.1) z.2.1) (P.x0 z.2.1) z.2.1 0 := rfl
  rw [h]
  cases side with
  | minus =>
    exact ne_of_gt (i.toInputs.h.sign_m (P.x0 z.2.1, z.2.1)
      ⟨(i.toInputs.h.geometry.interface_inside z.2.1).1.le, le_rfl⟩)
  | plus =>
    exact ne_of_lt (i.toInputs.h.sign_p (P.x0 z.2.1, z.2.1)
      ⟨le_rfl, (i.toInputs.h.geometry.interface_inside z.2.1).2.le⟩)
theorem fiface_eq_dir4 {t : ℝ} {v : (ℝ × ℝ) × ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    direction (boxT P E side t) (fsl P side t) v (ifaceBox P φm φp side t)
      = direction (coefBox P E side) (full (sideF P side)) (sliceLin v)
          (traceBoxCurve P (outer φm φp side) t) := by
  have hq : ifaceBox P φm φp side t ∈ boxT P E side t := ifaceBox_mem_boxT (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) (side := side) i t
  have h := fdir3_eq_dir4 (P := P) (E := E) (side := side) (t := t) (q := _) (v := v) i hq
    (sideF_contDiffOn_two (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i)
  rwa [show sliceL t (ifaceBox P φm φp side t) = traceBoxCurve P (outer φm φp side) t from rfl] at h
theorem iface_Abar_eq (t : ℝ) :
    asl P side t (ifaceBox P φm φp side t) = Abarf P φm φp side (0, (t, 0)) := rfl
theorem iface_Abaru_eq (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ) :
    dirc P E side t (asl P side t) ((1, 0), 0) (ifaceBox P φm φp side t)
      = Abaruf P φm φp side E (0, (t, 0)) := by
  rw [show dirc P E side t (asl P side t) ((1, 0), 0) (ifaceBox P φm φp side t)
      = direction (boxT P E side t) (asl P side t) ((1, 0), 0) (ifaceBox P φm φp side t) from rfl]
  rw [iface_eq_dir4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (t := t) (v := ((1, 0), 0)) i, sliceLin_apply]
  rfl
theorem iface_Abarx_eq (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ) :
    dirc P E side t (asl P side t) ((0, 1), 0) (ifaceBox P φm φp side t)
      = Abarxf P φm φp side E (0, (t, 0)) := by
  rw [show dirc P E side t (asl P side t) ((0, 1), 0) (ifaceBox P φm φp side t)
      = direction (boxT P E side t) (asl P side t) ((0, 1), 0) (ifaceBox P φm φp side t) from rfl]
  rw [iface_eq_dir4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (t := t) (v := ((0, 1), 0)) i, sliceLin_apply]
  rfl
theorem iface_Abare_eq (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ) :
    dirc P E side t (asl P side t) ((0, 0), 1) (ifaceBox P φm φp side t)
      = Abaref P φm φp side E (0, (t, 0)) := by
  rw [show dirc P E side t (asl P side t) ((0, 0), 1) (ifaceBox P φm φp side t)
      = direction (boxT P E side t) (asl P side t) ((0, 0), 1) (ifaceBox P φm φp side t) from rfl]
  rw [iface_eq_dir4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (t := t) (v := ((0, 0), 1)) i, sliceLin_apply]
  rfl
theorem iface_fbaru_eq (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ) :
    fdirc P E side t ((1, 0), 0) (ifaceBox P φm φp side t)
      = fbaruf P φm φp side E (0, (t, 0)) := by
  rw [show fdirc P E side t ((1, 0), 0) (ifaceBox P φm φp side t)
      = direction (boxT P E side t) (fsl P side t) ((1, 0), 0) (ifaceBox P φm φp side t) from rfl]
  rw [fiface_eq_dir4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (t := t) (v := ((1, 0), 0)) i, sliceLin_apply]
  rfl
theorem iface_fbarx_eq (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ) :
    fdirc P E side t ((0, 1), 0) (ifaceBox P φm φp side t)
      = fbarxf P φm φp side E (0, (t, 0)) := by
  rw [show fdirc P E side t ((0, 1), 0) (ifaceBox P φm φp side t)
      = direction (boxT P E side t) (fsl P side t) ((0, 1), 0) (ifaceBox P φm φp side t) from rfl]
  rw [fiface_eq_dir4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (t := t) (v := ((0, 1), 0)) i, sliceLin_apply]
  rfl
theorem iface_fbare_eq (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ) :
    fdirc P E side t ((0, 0), 1) (ifaceBox P φm φp side t)
      = fbaref P φm φp side E (0, (t, 0)) := by
  rw [show fdirc P E side t ((0, 0), 1) (ifaceBox P φm φp side t)
      = direction (boxT P E side t) (fsl P side t) ((0, 0), 1) (ifaceBox P φm φp side t) from rfl]
  rw [fiface_eq_dir4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (t := t) (v := ((0, 0), 1)) i, sliceLin_apply]
  rfl
theorem jTrace_eq_33 (i : SecondBarrierInputsSimple P φm φp p₀ E) (D : Pieces) (t : ℝ) :
    jTrace P φm φp side t
      = -(((Abaruf P φm φp side E (0, (t, 0)) * hTrace P φm φp side t
              + Abarxf P φm φp side E (0, (t, 0))) * hTrace P φm φp side t)
            + fbaruf P φm φp side E (0, (t, 0)) * hTrace P φm φp side t
            + fbarxf P φm φp side E (0, (t, 0)))
          / Abarf P φm φp side (0, (t, 0)) := by
  have hpt : ((outer φm φp side (P.x0 t) t, P.x0 t), (0 : ℝ)) = ifaceBox P φm φp side t := rfl
  have hid := q2Scalars_id33_zero (p₀ := p₀) (P := P) (φm := φm) (φp := φp) (E := E)
    i D side 0 t 0
  have hid' : Abarf P φm φp side (0, (t, 0)) * jTrace P φm φp side t
      + (Abaruf P φm φp side E (0, (t, 0)) * hTrace P φm φp side t
          + Abarxf P φm φp side E (0, (t, 0))) * hTrace P φm φp side t
      + fbaruf P φm φp side E (0, (t, 0)) * hTrace P φm φp side t
      + fbarxf P φm φp side E (0, (t, 0)) = 0 := by
    have h := hid
    simp only [Q2Scalars.id33, q2Scalars] at h
    rw [hpt] at h
    rw [iface_Abar_eq t, iface_Abaru_eq i t, iface_Abarx_eq i t, iface_fbaru_eq i t,
      iface_fbarx_eq i t, ← hTrace_eq i t] at h
    exact h
  rw [eq_div_iff (Abarf_ne (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i
    (0, (t, 0)))]
  linarith
theorem zTrace_eq_34 (i : SecondBarrierInputsSimple P φm φp p₀ E) (D : Pieces) (t : ℝ) :
    zTrace P φm φp side E t
      = -(((Abaruf P φm φp side E (0, (t, 0)) * hTrace P φm φp side t
              + fbaruf P φm φp side E (0, (t, 0))) * wTrace P φm φp E side t)
            + Abaref P φm φp side E (0, (t, 0)) * hTrace P φm φp side t
            + fbaref P φm φp side E (0, (t, 0))
            + (deriv (fun σ => outer φm φp side (P.x0 σ) σ) t
                - deriv P.x0 t * hTrace P φm φp side t)
            - jTrace P φm φp side t)
          / Abarf P φm φp side (0, (t, 0)) := by
  have hpt : ((outer φm φp side (P.x0 t) t, P.x0 t), (0 : ℝ)) = ifaceBox P φm φp side t := rfl
  have hid := q2Scalars_id34_zero (p₀ := p₀) (P := P) (φm := φm) (φp := φp) (E := E)
    i D side 0 t 0
  have hid' : Abarf P φm φp side (0, (t, 0)) * zTrace P φm φp side E t
      + (Abaruf P φm φp side E (0, (t, 0)) * hTrace P φm φp side t
          + fbaruf P φm φp side E (0, (t, 0))) * wTrace P φm φp E side t
      + Abaref P φm φp side E (0, (t, 0)) * hTrace P φm φp side t
      + fbaref P φm φp side E (0, (t, 0))
      + (deriv (fun σ => outer φm φp side (P.x0 σ) σ) t
          - deriv P.x0 t * hTrace P φm φp side t)
      - jTrace P φm φp side t = 0 := by
    have h := hid
    simp only [Q2Scalars.id34, q2Scalars] at h
    rw [hpt] at h
    rw [iface_Abar_eq t, iface_Abaru_eq i t, iface_fbaru_eq i t, iface_Abare_eq i t,
      iface_fbare_eq i t, ← hTrace_eq i t] at h
    exact h
  rw [eq_div_iff (Abarf_ne (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i
    (0, (t, 0)))]
  linarith
noncomputable def idf : ℝ × (ℝ × ℝ) → ℝ := fun z => z.1
noncomputable def hf (P : EquationData) (φm φp : Field) (side : Side) : ℝ × (ℝ × ℝ) → ℝ :=
  fun z => hTrace P φm φp side z.2.1
noncomputable def jf (P : EquationData) (φm φp : Field) (side : Side) : ℝ × (ℝ × ℝ) → ℝ :=
  fun z => jTrace P φm φp side z.2.1
noncomputable def zf (P : EquationData) (φm φp : Field) (side : Side) (E : ℝ) :
    ℝ × (ℝ × ℝ) → ℝ :=
  fun z => zTrace P φm φp side E z.2.1
noncomputable def wf (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side) :
    ℝ × (ℝ × ℝ) → ℝ :=
  fun z => wTrace P φm φp E side z.2.1
noncomputable def vf (P : EquationData) (D : Pieces) (side : Side) : ℝ × (ℝ × ℝ) → ℝ :=
  fun z => vTrace P D side z.2.1
noncomputable def cf (P : EquationData) : ℝ × (ℝ × ℝ) → ℝ := fun z => deriv P.x0 z.2.1
noncomputable def rhof (p₀ : ℝ → ℝ) : ℝ × (ℝ × ℝ) → ℝ := fun z => deriv p₀ z.2.1
theorem familyT_eq_fderiv {F : ℝ × (ℝ × ℝ) → ℝ} {z : ℝ × (ℝ × ℝ)}
    (hF : DifferentiableAt ℝ F z) :
    familyT (fun ξ t p => F (ξ, (t, p))) z.1 z.2.1 z.2.2 = fderiv ℝ F z (0, (1, 0)) := by
  have hinj : HasDerivAt (fun q : ℝ => (z.1, (q, z.2.2))) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) z.2.1 :=
    (hasDerivAt_const z.2.1 z.1).prodMk
      ((hasDerivAt_id z.2.1).prodMk (hasDerivAt_const z.2.1 z.2.2))
  have h := hF.hasFDerivAt.comp_hasDerivAt z.2.1 hinj
  simpa only [familyT, Function.comp_def] using h.deriv
theorem contDiffOn_idf {J : Set ℝ} {r : ℝ} : ContDiffOn ℝ 1 (idf) (parDom J p₀ r) := by
  have : idf = fun z : ℝ × (ℝ × ℝ) => z.1 := rfl
  rw [this]
  exact contDiffOn_fst
theorem contDiffOn_hf (i : SecondBarrierInputsSimple P φm φp p₀ E) {r : ℝ} :
    ContDiffOn ℝ 1 (hf P φm φp side) (parDom (layerDomain side) p₀ r) :=
  contDiffOn_tlift (J := layerDomain side) (p₀ := p₀) (r := r)
    (contDiff_hTrace (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i)
theorem contDiffOn_wf (i : SecondBarrierInputsSimple P φm φp p₀ E) {r : ℝ} :
    ContDiffOn ℝ 1 (wf P φm φp E side) (parDom (layerDomain side) p₀ r) :=
  contDiffOn_tlift (J := layerDomain side) (p₀ := p₀) (r := r)
    (contDiff_wTrace (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i)
theorem contDiffOn_vf (i : SecondBarrierInputsSimple P φm φp p₀ E) {D : Pieces} {r : ℝ}
    (hO : ContDiffOn ℝ 1 (Function.uncurry (D.outer2 side)) (sideDomain P side)) :
    ContDiffOn ℝ 1 (vf P D side) (parDom (layerDomain side) p₀ r) :=
  contDiffOn_tlift (J := layerDomain side) (p₀ := p₀) (r := r)
    (contDiff_vTrace (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i hO)
theorem contDiffOn_cf (i : SecondBarrierInputsSimple P φm φp p₀ E) {r : ℝ} :
    ContDiffOn ℝ 1 (cf P) (parDom (layerDomain side) p₀ r) :=
  contDiffOn_tlift (J := layerDomain side) (p₀ := p₀) (r := r)
    ((i.toInputs.hx.deriv' (n := 2)).of_le (by norm_num))
theorem contDiffOn_rhof {hp0 : ContDiff ℝ 3 p₀} {J : Set ℝ} {r : ℝ} :
    ContDiffOn ℝ 1 (rhof p₀) (parDom J p₀ r) :=
  contDiffOn_tlift (J := J) (p₀ := p₀) (r := r) ((hp0.deriv' (n := 2)).of_le (by norm_num))
theorem jf_eq (i : SecondBarrierInputsSimple P φm φp p₀ E) (D : Pieces) :
    jf P φm φp side = fun z => -(((Abaruf P φm φp side E z * hf P φm φp side z
            + Abarxf P φm φp side E z) * hf P φm φp side z)
          + fbaruf P φm φp side E z * hf P φm φp side z
          + fbarxf P φm φp side E z)
        / Abarf P φm φp side z := by
  funext z
  exact jTrace_eq_33 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i D z.2.1
theorem contDiffOn_jf (i : SecondBarrierInputsSimple P φm φp p₀ E) (D : Pieces) {r : ℝ} :
    ContDiffOn ℝ 1 (jf P φm φp side) (parDom (layerDomain side) p₀ r) := by
  rw [jf_eq (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i D]
  have hnum : ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) =>
      ((Abaruf P φm φp side E z * hf P φm φp side z + Abarxf P φm φp side E z) * hf P φm φp side z)
        + fbaruf P φm φp side E z * hf P φm φp side z
        + fbarxf P φm φp side E z) (parDom (layerDomain side) p₀ r) :=
    ((((contDiffOn_Abaruf (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (r := r) i).mul
          (contDiffOn_hf (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (r := r) i)).add
        (contDiffOn_Abarxf (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (r := r) i)).mul
      (contDiffOn_hf (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (r := r) i)).add
      ((contDiffOn_fbaruf (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (r := r) i).mul
        (contDiffOn_hf (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (r := r) i)) |>.add
      (contDiffOn_fbarxf (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (r := r) i)
  exact hnum.neg.div (contDiffOn_Abarf (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    (side := side) (r := r) i)
    (fun z _ => Abarf_ne (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i z)
theorem zf_eq (i : SecondBarrierInputsSimple P φm φp p₀ E) (D : Pieces) :
    zf P φm φp side E = fun z => -(((Abaruf P φm φp side E z * hf P φm φp side z
            + fbaruf P φm φp side E z) * wf P φm φp E side z)
          + Abaref P φm φp side E z * hf P φm φp side z
          + fbaref P φm φp side E z
          + (deriv (fun σ => outer φm φp side (P.x0 σ) σ) z.2.1
              - deriv P.x0 z.2.1 * hf P φm φp side z)
          - jf P φm φp side z)
        / Abarf P φm φp side z := by
  funext z
  exact zTrace_eq_34 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i D z.2.1
theorem contDiffOn_zf (i : SecondBarrierInputsSimple P φm φp p₀ E) (D : Pieces) {r : ℝ} :
    ContDiffOn ℝ 1 (zf P φm φp side E) (parDom (layerDomain side) p₀ r) := by
  rw [zf_eq (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i D]
  have hAu := contDiffOn_Abaruf (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (r := r) i
  have hFu := contDiffOn_fbaruf (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (r := r) i
  have hAx := contDiffOn_Abarxf (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (r := r) i
  have hFx := contDiffOn_fbarxf (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (r := r) i
  have hAe := contDiffOn_Abaref (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (r := r) i
  have hFe := contDiffOn_fbaref (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (r := r) i
  have hh := contDiffOn_hf (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (r := r) i
  have hw := contDiffOn_wf (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (r := r) i
  have hj := contDiffOn_jf (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (r := r) i D
  have htau : ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) => deriv (fun σ => outer φm φp side (P.x0 σ) σ) z.2.1
      - deriv P.x0 z.2.1 * hf P φm φp side z) (parDom (layerDomain side) p₀ r) := by
    have h1 : ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) => deriv (fun σ => outer φm φp side (P.x0 σ) σ) z.2.1)
        (parDom (layerDomain side) p₀ r) :=
      contDiffOn_tlift (J := layerDomain side) (p₀ := p₀) (r := r)
        (((outer_trace_contDiff (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i side).deriv'
          (n := 2)).of_le (by norm_num))
    exact h1.sub ((contDiffOn_cf (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      (side := side) (r := r) i).mul hh)
  have hnum : ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) =>
      ((Abaruf P φm φp side E z * hf P φm φp side z + fbaruf P φm φp side E z) * wf P φm φp E side z)
        + Abaref P φm φp side E z * hf P φm φp side z
        + fbaref P φm φp side E z
        + (deriv (fun σ => outer φm φp side (P.x0 σ) σ) z.2.1
            - deriv P.x0 z.2.1 * hf P φm φp side z)
        - jf P φm φp side z) (parDom (layerDomain side) p₀ r) :=
    ((((hAu.mul hh).add hFu).mul hw).add (hAe.mul hh)).add hFe |>.add htau |>.sub hj
  exact hnum.neg.div (contDiffOn_Abarf (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    (side := side) (r := r) i)
    (fun z _ => Abarf_ne (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i z)
theorem contDiffOn_Phif {D : Pieces} {r : ℝ}
    (hQ0c : FamilyClass (layerDomain side) p₀ r (D.Q0 side)) :
    ContDiffOn ℝ 1 (Phif D side) (parDom (layerDomain side) p₀ r) := hQ0c.xi_c1
theorem contDiffOn_Q1f {D : Pieces} {r : ℝ}
    (hQ1c : FamilyClass (layerDomain side) p₀ r (D.Q1 side)) :
    ContDiffOn ℝ 1 (Q1f D side) (parDom (layerDomain side) p₀ r) := hQ1c.joint_c1
theorem contDiffOn_Q1xif {D : Pieces} {r : ℝ}
    (hQ1c : FamilyClass (layerDomain side) p₀ r (D.Q1 side)) :
    ContDiffOn ℝ 1 (Q1xif D side) (parDom (layerDomain side) p₀ r) := hQ1c.xi_c1
theorem contDiffOn_Q0tf {D : Pieces} {r : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hQ0 : ∀ s, D.Q0 s = Q0cand P φm φp s)
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t) :
    ContDiffOn ℝ 1 (Q0tf D side) (parDom (layerDomain side) p₀ r) := by
  have hfun : Q0tf D side = fun z : ℝ × (ℝ × ℝ) =>
      familyT (Q0cand P φm φp side) z.1 z.2.1 z.2.2 := by
    funext z
    simp only [Q0tf]
    rw [hQ0]
  rw [hfun]
  intro z hz
  have h3 : ContDiffAt ℝ 3 (fun v : ℝ × (ℝ × ℝ) =>
      Q0cand P φm φp side v.1 v.2.1 v.2.2) z :=
    Q0cand_contDiffAt i hz.1 (htube z.2.1 z.2.2 hz.2)
  have hcd : ContDiffAt ℝ 1 (fun w : ℝ × (ℝ × ℝ) =>
      fderiv ℝ (fun v : ℝ × (ℝ × ℝ) => Q0cand P φm φp side v.1 v.2.1 v.2.2) w (0, (1, 0))) z :=
    ((h3.fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiffAt_const (c := ((0 : ℝ), (1 : ℝ), (0 : ℝ)))))
  exact hcd.contDiffWithinAt.congr
    (fun w hw => familyT_eq_fderiv ((Q0cand_contDiffAt i hw.1 (htube w.2.1 w.2.2 hw.2)).differentiableAt
      (by norm_num)))
    (familyT_eq_fderiv (h3.differentiableAt (by norm_num)))
theorem contDiffOn_Q0pf {D : Pieces} {r : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hQ0 : ∀ s, D.Q0 s = Q0cand P φm φp s)
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t) :
    ContDiffOn ℝ 1 (Q0pf D side) (parDom (layerDomain side) p₀ r) := by
  have hfun : Q0pf D side = fun z : ℝ × (ℝ × ℝ) =>
      familyP (Q0cand P φm φp side) z.1 z.2.1 z.2.2 := by
    funext z
    simp only [Q0pf]
    rw [hQ0]
  rw [hfun]
  exact (familyP_Q0cand_contDiffOn (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i htube side).of_le
    (by norm_num)
noncomputable def Lf (P : EquationData) (φm φp : Field) (side : Side) (E : ℝ) :
    ℝ × (ℝ × ℝ) → ℝ :=
  fun z => idf z * hf P φm φp side z + wf P φm φp E side z
noncomputable def Bf (P : EquationData) (D : Pieces) (φm φp : Field) (side : Side) (E : ℝ) :
    ℝ × (ℝ × ℝ) → ℝ :=
  fun z => Lf P φm φp side E z + Q1f D side z
noncomputable def Mf (P : EquationData) (D : Pieces) (φm φp : Field) (side : Side) (E : ℝ) :
    ℝ × (ℝ × ℝ) → ℝ :=
  fun z => (2 : ℝ)⁻¹ * idf z ^ 2 * jf P φm φp side z + idf z * zf P φm φp side E z
    + vf P D side z
noncomputable def A1f (P : EquationData) (D : Pieces) (φm φp : Field) (side : Side) (E : ℝ) :
    ℝ × (ℝ × ℝ) → ℝ :=
  fun z => A02f P φm φp D side E z * Bf P D φm φp side E z
    + idf z * A12f P φm φp D side E z + Ae2f P φm φp D side E z
noncomputable def A2f (P : EquationData) (D : Pieces) (φm φp : Field) (side : Side) (E : ℝ) :
    ℝ × (ℝ × ℝ) → ℝ :=
  fun z => A02f P φm φp D side E z * Mf P D φm φp side E z
    + (2 : ℝ)⁻¹ * A22f P φm φp D side E ((1, 0), 0) ((1, 0), 0) z * Bf P D φm φp side E z ^ 2
    + idf z * A22f P φm φp D side E ((0, 1), 0) ((1, 0), 0) z * Bf P D φm φp side E z
    + A22f P φm φp D side E ((0, 0), 1) ((1, 0), 0) z * Bf P D φm φp side E z
    + (2 : ℝ)⁻¹ * idf z ^ 2 * A22f P φm φp D side E ((0, 1), 0) ((0, 1), 0) z
    + idf z * A22f P φm φp D side E ((0, 0), 1) ((0, 1), 0) z
    + (2 : ℝ)⁻¹ * A22f P φm φp D side E ((0, 0), 1) ((0, 0), 1) z
noncomputable def S4fun (P : EquationData) (φm φp : Field) (p₀ : ℝ → ℝ) (D : Pieces)
    (side : Side) (E : ℝ) : ℝ × (ℝ × ℝ) → ℝ :=
  fun z => (A0f P φm φp D side z - Abarf P φm φp side z)
      * (idf z * jf P φm φp side z + zf P φm φp side E z)
    + hf P φm φp side z
      * ((A02f P φm φp D side E z - Abaruf P φm φp side E z) * Lf P φm φp side E z
        + idf z * (A12f P φm φp D side E z - Abarxf P φm φp side E z)
        + (Ae2f P φm φp D side E z - Abaref P φm φp side E z))
    + (fu2f P φm φp D side E z - fbaruf P φm φp side E z) * Lf P φm φp side E z
    + idf z * (fx2f P φm φp D side E z - fbarxf P φm φp side E z)
    + (fe2f P φm φp D side E z - fbaref P φm φp side E z)
    + (A02f P φm φp D side E z * hf P φm φp side z + fu2f P φm φp D side E z) * Q1f D side z
    + (A1f P D φm φp side E z - cf P z) * Q1xif D side z
    + A2f P D φm φp side E z * Phif D side z
    + Q0tf D side z
    + rhof p₀ z * Q0pf D side z
theorem contDiffOn_Lf (i : SecondBarrierInputsSimple P φm φp p₀ E) {r : ℝ} :
    ContDiffOn ℝ 1 (Lf P φm φp side E) (parDom (layerDomain side) p₀ r) :=
  ((contDiffOn_idf (J := layerDomain side) (p₀ := p₀) (r := r)).mul
      (contDiffOn_hf (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (r := r) i)).add
    (contDiffOn_wf (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (r := r) i)
theorem contDiffOn_Bf (i : SecondBarrierInputsSimple P φm φp p₀ E) {D : Pieces} {r : ℝ}
    (hQ1c : FamilyClass (layerDomain side) p₀ r (D.Q1 side)) :
    ContDiffOn ℝ 1 (Bf P D φm φp side E) (parDom (layerDomain side) p₀ r) :=
  (contDiffOn_Lf (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (r := r) i).add
    (contDiffOn_Q1f (p₀ := p₀) (side := side) (r := r) hQ1c)
theorem contDiffOn_Mf (i : SecondBarrierInputsSimple P φm φp p₀ E) {D : Pieces} {r : ℝ}
    (hO : ContDiffOn ℝ 1 (Function.uncurry (D.outer2 side)) (sideDomain P side)) :
    ContDiffOn ℝ 1 (Mf P D φm φp side E) (parDom (layerDomain side) p₀ r) :=
  (((contDiffOn_const.mul ((contDiffOn_idf (J := layerDomain side) (p₀ := p₀) (r := r)).pow 2)).mul
      (contDiffOn_jf (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (r := r) i D)).add
    ((contDiffOn_idf (J := layerDomain side) (p₀ := p₀) (r := r)).mul
      (contDiffOn_zf (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (r := r) i D))).add
    (contDiffOn_vf (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (r := r) i hO)
theorem contDiffOn_A1f (i : SecondBarrierInputsSimple P φm φp p₀ E) {D : Pieces} {r : ℝ}
    (hQ0 : ∀ s, D.Q0 s = Q0cand P φm φp s)
    (hQ0c : FamilyClass (layerDomain side) p₀ r (D.Q0 side))
    (hQ1c : FamilyClass (layerDomain side) p₀ r (D.Q1 side))
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t) :
    ContDiffOn ℝ 1 (A1f P D φm φp side E) (parDom (layerDomain side) p₀ r) :=
  (((contDiffOn_A02f (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (r := r)
      (D := D) i hQ0 hQ0c htube).mul
    (contDiffOn_Bf (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (r := r)
      (D := D) i hQ1c)).add
    ((contDiffOn_idf (J := layerDomain side) (p₀ := p₀) (r := r)).mul
      (contDiffOn_A12f (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (r := r)
        (D := D) i hQ0 hQ0c htube))).add
    (contDiffOn_Ae2f (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (r := r)
      (D := D) i hQ0 hQ0c htube)
theorem contDiffOn_A2f (i : SecondBarrierInputsSimple P φm φp p₀ E) {D : Pieces} {r : ℝ}
    (hO : ContDiffOn ℝ 1 (Function.uncurry (D.outer2 side)) (sideDomain P side))
    (hQ0 : ∀ s, D.Q0 s = Q0cand P φm φp s)
    (hQ0c : FamilyClass (layerDomain side) p₀ r (D.Q0 side))
    (hQ1c : FamilyClass (layerDomain side) p₀ r (D.Q1 side))
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t) :
    ContDiffOn ℝ 1 (A2f P D φm φp side E) (parDom (layerDomain side) p₀ r) := by
  have hA0 := contDiffOn_A02f (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (r := r) (D := D) i hQ0 hQ0c htube
  have hM := contDiffOn_Mf (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (r := r) (D := D) i hO
  have hB := contDiffOn_Bf (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (r := r) (D := D) i hQ1c
  have hI := contDiffOn_idf (J := layerDomain side) (p₀ := p₀) (r := r)
  have huu := contDiffOn_A22f (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (r := r) (D := D) i hQ0 hQ0c htube ((1, 0), 0) ((1, 0), 0)
  have hux := contDiffOn_A22f (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (r := r) (D := D) i hQ0 hQ0c htube ((0, 1), 0) ((1, 0), 0)
  have hue := contDiffOn_A22f (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (r := r) (D := D) i hQ0 hQ0c htube ((0, 0), 1) ((1, 0), 0)
  have hxx := contDiffOn_A22f (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (r := r) (D := D) i hQ0 hQ0c htube ((0, 1), 0) ((0, 1), 0)
  have hxe := contDiffOn_A22f (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (r := r) (D := D) i hQ0 hQ0c htube ((0, 0), 1) ((0, 1), 0)
  have hee := contDiffOn_A22f (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (r := r) (D := D) i hQ0 hQ0c htube ((0, 0), 1) ((0, 0), 1)
  have huu' : ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) =>
      (2 : ℝ)⁻¹ * A22f P φm φp D side E ((1, 0), 0) ((1, 0), 0) z * Bf P D φm φp side E z ^ 2)
      (parDom (layerDomain side) p₀ r) :=
    (contDiffOn_const (c := (2 : ℝ)⁻¹)).mul huu |>.mul (hB.pow 2)
  have hxx' : ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) =>
      (2 : ℝ)⁻¹ * idf z ^ 2 * A22f P φm φp D side E ((0, 1), 0) ((0, 1), 0) z)
      (parDom (layerDomain side) p₀ r) :=
    (contDiffOn_const (c := (2 : ℝ)⁻¹)).mul (hI.pow 2) |>.mul hxx
  have hee' : ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) =>
      (2 : ℝ)⁻¹ * A22f P φm φp D side E ((0, 0), 1) ((0, 0), 1) z)
      (parDom (layerDomain side) p₀ r) :=
    (contDiffOn_const (c := (2 : ℝ)⁻¹)).mul hee
  exact ((((((hA0.mul hM).add huu').add ((hI.mul hux).mul hB)).add (hue.mul hB)).add hxx').add
    (hI.mul hxe)).add hee'
theorem contDiffOn_S4fun (i : SecondBarrierInputsSimple P φm φp p₀ E) {D : Pieces} {r : ℝ}
    (hO : ContDiffOn ℝ 1 (Function.uncurry (D.outer2 side)) (sideDomain P side))
    (hQ0 : ∀ s, D.Q0 s = Q0cand P φm φp s)
    (hQ0c : FamilyClass (layerDomain side) p₀ r (D.Q0 side))
    (hQ1c : FamilyClass (layerDomain side) p₀ r (D.Q1 side))
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t)
    (hp0 : ContDiff ℝ 3 p₀) :
    ContDiffOn ℝ 1 (S4fun P φm φp p₀ D side E) (parDom (layerDomain side) p₀ r) := by
  have hI := contDiffOn_idf (J := layerDomain side) (p₀ := p₀) (r := r)
  have hh := contDiffOn_hf (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (r := r) i
  have hj := contDiffOn_jf (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (r := r) i D
  have hz := contDiffOn_zf (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (r := r) i D
  have hA0 := contDiffOn_A0f (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (r := r) (D := D) i hQ0 hQ0c htube
  have hAb := contDiffOn_Abarf (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (r := r) i
  have hL := contDiffOn_Lf (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (r := r) i
  have hAu := contDiffOn_A02f (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (r := r) (D := D) i hQ0 hQ0c htube
  have hAbu := contDiffOn_Abaruf (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (r := r) i
  have hAx := contDiffOn_A12f (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (r := r) (D := D) i hQ0 hQ0c htube
  have hAbx := contDiffOn_Abarxf (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (r := r) i
  have hAe := contDiffOn_Ae2f (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (r := r) (D := D) i hQ0 hQ0c htube
  have hAbe := contDiffOn_Abaref (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (r := r) i
  have hfu := contDiffOn_fu2f (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (r := r) (D := D) i hQ0 hQ0c htube
  have hfbu := contDiffOn_fbaruf (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (r := r) i
  have hfx := contDiffOn_fx2f (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (r := r) (D := D) i hQ0 hQ0c htube
  have hfbx := contDiffOn_fbarxf (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (r := r) i
  have hfe := contDiffOn_fe2f (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (r := r) (D := D) i hQ0 hQ0c htube
  have hfbe := contDiffOn_fbaref (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (r := r) i
  have hQ1 := contDiffOn_Q1f (p₀ := p₀) (side := side) (r := r) hQ1c
  have hA1 := contDiffOn_A1f (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (r := r) (D := D) i hQ0 hQ0c hQ1c htube
  have hc := contDiffOn_cf (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (r := r) i
  have hQ1x := contDiffOn_Q1xif (p₀ := p₀) (side := side) (r := r) hQ1c
  have hA2 := contDiffOn_A2f (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (r := r) (D := D) i hO hQ0 hQ0c hQ1c htube
  have hPhi := contDiffOn_Phif (p₀ := p₀) (side := side) (r := r) hQ0c
  have hQ0t := contDiffOn_Q0tf (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (r := r) (D := D) i hQ0 htube
  have hr := contDiffOn_rhof (p₀ := p₀) (J := layerDomain side) (r := r) (hp0 := hp0)
  have hQ0p := contDiffOn_Q0pf (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (r := r) (D := D) i hQ0 htube
  have h1 : ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) => (A0f P φm φp D side z - Abarf P φm φp side z)
      * (idf z * jf P φm φp side z + zf P φm φp side E z)) (parDom (layerDomain side) p₀ r) :=
    (hA0.sub hAb).mul ((hI.mul hj).add hz)
  have h2 : ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) => hf P φm φp side z
      * ((A02f P φm φp D side E z - Abaruf P φm φp side E z) * Lf P φm φp side E z
        + idf z * (A12f P φm φp D side E z - Abarxf P φm φp side E z)
        + (Ae2f P φm φp D side E z - Abaref P φm φp side E z)))
      (parDom (layerDomain side) p₀ r) :=
    hh.mul ((((hAu.sub hAbu).mul hL).add (hI.mul (hAx.sub hAbx))).add (hAe.sub hAbe))
  have h3 : ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) =>
      (fu2f P φm φp D side E z - fbaruf P φm φp side E z) * Lf P φm φp side E z)
      (parDom (layerDomain side) p₀ r) := (hfu.sub hfbu).mul hL
  have h4 : ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) =>
      idf z * (fx2f P φm φp D side E z - fbarxf P φm φp side E z))
      (parDom (layerDomain side) p₀ r) := hI.mul (hfx.sub hfbx)
  have h5 : ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) =>
      (fe2f P φm φp D side E z - fbaref P φm φp side E z)) (parDom (layerDomain side) p₀ r) :=
    hfe.sub hfbe
  have h6 : ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) =>
      (A02f P φm φp D side E z * hf P φm φp side z + fu2f P φm φp D side E z) * Q1f D side z)
      (parDom (layerDomain side) p₀ r) := ((hAu.mul hh).add hfu).mul hQ1
  have h7 : ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) =>
      (A1f P D φm φp side E z - cf P z) * Q1xif D side z) (parDom (layerDomain side) p₀ r) :=
    (hA1.sub hc).mul hQ1x
  have h8 : ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) =>
      A2f P D φm φp side E z * Phif D side z) (parDom (layerDomain side) p₀ r) := hA2.mul hPhi
  have h10 : ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) => rhof p₀ z * Q0pf D side z)
      (parDom (layerDomain side) p₀ r) := hr.mul hQ0p
  have hgoal := ((((((((h1.add h2).add h3).add h4).add h5).add h6).add h7).add h8).add hQ0t).add h10
  exact hgoal
theorem q2Source_contDiffOn_one {D : Pieces} {q q' r : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hO : ContDiffOn ℝ 1 (Function.uncurry (D.outer2 side)) (sideDomain P side))
    (hQ0 : ∀ s, D.Q0 s = Q0cand P φm φp s)
    (hQ1 : D.Q1 side = Q1cand P φm φp q q' E side)
    (hQ0c : FamilyClass (layerDomain side) p₀ r (D.Q0 side))
    (hQ1c : FamilyClass (layerDomain side) p₀ r (D.Q1 side))
    (hS2 : ∀ t, ContDiffOn ℝ 1 (sideDx P side (D.outer2 side) t) (sideInterval P side t))
    (hQ0t : ∀ x t p, x ∈ layerDomain side → |p - p₀ t| < r →
      HasDerivAt (fun σ => D.Q0 side x σ p) (familyT (D.Q0 side) x t p) t)
    (hQ1t : ∀ x t p, x ∈ layerDomain side → |p - p₀ t| < r →
      HasDerivAt (fun σ => D.Q1 side x σ p) (familyT (D.Q1 side) x t p) t)
    (hQ0p : ∀ x t p, x ∈ layerDomain side → |p - p₀ t| < r →
      HasDerivAt (fun σ => D.Q0 side x t σ) (familyP (D.Q0 side) x t p) p)
    (hQ1p : ∀ x t p, x ∈ layerDomain side → |p - p₀ t| < r →
      HasDerivAt (fun σ => D.Q1 side x t σ) (familyP (D.Q1 side) x t p) p)
    (hQ0law : ∀ τ p, |p - p₀ τ| < r → D.Q0 side 0 τ p = p - outer φm φp side (P.x0 τ) τ)
    (hQ1law : ∀ τ p, |p - p₀ τ| < r → D.Q1 side 0 τ p = -regular1 P φm φp E side (P.x0 τ) τ)
    (hOeq : D.outer2 side = outer2Frozen P φm φp E side)
    (hq : 0 < q) (hq' : 0 < q')
    (hg : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t)
    (ht : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t)
    (hrr : r ≤ min (q / 2) (q' / 2))
    (hp0 : ContDiff ℝ 3 p₀) :
    ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) => q2Source P φm φp p₀ E D side z.1 z.2.1 z.2.2)
      (layerDomain side ×ˢ parameterDomain p₀ r) := by
  have hS4 : ContDiffOn ℝ 1 (S4fun P φm φp p₀ D side E) (parDom (layerDomain side) p₀ r) :=
    contDiffOn_S4fun (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (D := D)
      (r := r) i hO hQ0 hQ0c hQ1c ht hp0
  refine hS4.congr (fun z hz => ?_)
  rw [q2Source_eq_S (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (D := D)
    (q := q) (q' := q') (r := r) (ξ := z.1) (t := z.2.1) (p := z.2.2) i hO hQ0 hQ1 hQ0c hQ1c
    (hS2 z.2.1) (fun x hx => hQ0t x z.2.1 z.2.2 hx hz.2) (fun x hx => hQ1t x z.2.1 z.2.2 hx hz.2)
    (fun x hx => hQ0p x z.2.1 z.2.2 hx hz.2) (fun x hx => hQ1p x z.2.1 z.2.2 hx hz.2)
    hp0.continuous (fun τ hτ => hQ0law τ z.2.2 hτ) (fun τ hτ => hQ1law τ z.2.2 hτ)
    hOeq hq hq' hg ht hrr hz.1 hz.2]
  simp only [Q2Scalars.S, Q2Scalars.A1, Q2Scalars.A2, Q2Scalars.L, Q2Scalars.B, Q2Scalars.M,
    q2Scalars]
  rw [show ((outer φm φp side (P.x0 z.2.1) z.2.1, P.x0 z.2.1), (0 : ℝ))
    = ifaceBox P φm φp side z.2.1 from rfl]
  rw [iface_Abar_eq z.2.1, iface_Abaru_eq i z.2.1, iface_Abarx_eq i z.2.1,
    iface_Abare_eq i z.2.1, iface_fbaru_eq i z.2.1, iface_fbarx_eq i z.2.1,
    iface_fbare_eq i z.2.1]
  simp only [S4fun, Lf, Bf, Mf, A1f, A2f, idf, A0f, A02f, A12f, Ae2f, A22f, fu2f, fx2f, fe2f,
    Abarf, Abaruf, Abarxf, Abaref, fbaruf, fbarxf, fbaref, Phif, Q1f, Q1xif, Q0tf, Q0pf,
    hf, jf, zf, wf, vf, cf, rhof, jTrace, zTrace, wTrace, vTrace,
    hTrace_eq (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i z.2.1]
end Rev128SecondOrderBarrier
