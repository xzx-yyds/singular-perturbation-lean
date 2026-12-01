import SingularPerturbation.Archive.Matching

open Set Filter MeasureTheory
open scoped Topology intervalIntegral ContDiff
open DiplomPhysical.FiniteInterval
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.VariationTwo
open DiplomPhysical.Pullback.SideJets
namespace DiplomPhysical.Pullback.ProtoR7
theorem variation_c1 {α β : ℝ → ℝ → ℝ} (d : ℝ)
    (ha : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => α p.1 p.2) strip)
    (hb : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => β p.1 p.2) strip) :
    ContDiffOn ℝ 1
      (fun p : ℝ × ℝ => variation (fun z => α z p.2) (fun z => β z p.2) d p.1) strip := by
  have hE : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => factor (fun z => α z p.2) p.1) strip :=
    Real.contDiff_exp.comp_contDiffOn (primitive_order 1 (f := fun q t => α q t) ha)
  have hQ : ContDiffOn ℝ 1
      (fun p : ℝ × ℝ => β p.1 p.2 / factor (fun z => α z p.2) p.1) strip :=
    hb.div hE (fun p _ => (factor_pos (fun z => α z p.2) p.1).ne')
  have hint : ContDiffOn ℝ 1
      (fun p : ℝ × ℝ => ∫ q in (0 : ℝ)..p.1, β q p.2 / factor (fun z => α z p.2) q) strip :=
    primitive_order 1 (f := fun q t => β q t / factor (fun z => α z t) q) hQ
  exact hE.mul ((contDiffOn_const (c := d)).add hint)
noncomputable def varTrace (α β : ℝ → ℝ → ℝ) (d : ℝ) (t : ℝ) : ℝ :=
  variation (fun z => α z t) (fun z => β z t) d 1
theorem varTrace_hasDerivAt {α β : ℝ → ℝ → ℝ} (d : ℝ)
    (ha : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => α p.1 p.2) strip)
    (hb : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => β p.1 p.2) strip) (t : ℝ) :
    HasDerivAt (fun z => varTrace α β d z)
      (direction strip (fun p : ℝ × ℝ => variation (fun z => α z p.2) (fun z => β z p.2) d p.1)
        ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), t)) t := by
  have hG := variation_c1 (α := α) (β := β) d ha hb
  have hu : UniqueDiffOn ℝ strip := uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ
  have hm : ((1 : ℝ), t) ∈ strip := ⟨⟨zero_le_one, le_rfl⟩, trivial⟩
  have H : HasFDerivWithinAt
      (fun p : ℝ × ℝ => variation (fun z => α z p.2) (fun z => β z p.2) d p.1)
      (fderivWithin ℝ
        (fun p : ℝ × ℝ => variation (fun z => α z p.2) (fun z => β z p.2) d p.1) strip ((1 : ℝ), t))
      strip ((1 : ℝ), t) :=
    (hG.differentiableOn one_ne_zero _ hm).hasFDerivWithinAt
  have hpath : HasDerivAt (fun z : ℝ => ((1 : ℝ), z)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t (1 : ℝ)).prodMk (hasDerivAt_id t)
  have hmem : ∀ᶠ z in 𝓝 t, ((1 : ℝ), z) ∈ strip :=
    Eventually.of_forall (fun z => (show ((1 : ℝ), z) ∈ strip from ⟨⟨zero_le_one, le_rfl⟩, trivial⟩))
  have c := H.comp_hasDerivAt t hpath hmem
  simpa only [direction, varTrace, Function.comp_def] using c
theorem varTrace_deriv_continuous {α β : ℝ → ℝ → ℝ} (d : ℝ)
    (ha : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => α p.1 p.2) strip)
    (hb : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => β p.1 p.2) strip) :
    Continuous (fun t => direction strip
      (fun p : ℝ × ℝ => variation (fun z => α z p.2) (fun z => β z p.2) d p.1)
      ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), t)) := by
  have hG := variation_c1 (α := α) (β := β) d ha hb
  have hu : UniqueDiffOn ℝ strip := uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ
  have hfd : ContDiffOn ℝ 0
      (fun p : ℝ × ℝ => fderivWithin ℝ
        (fun p : ℝ × ℝ => variation (fun z => α z p.2) (fun z => β z p.2) d p.1) strip p) strip :=
    hG.fderivWithin hu (by norm_num)
  have hpt : Continuous (fun t : ℝ => ((1 : ℝ), t)) := continuous_const.prodMk continuous_id
  have hmap : ∀ t, ((1 : ℝ), t) ∈ strip := fun t => ⟨⟨zero_le_one, le_rfl⟩, trivial⟩
  have hcomp : ContinuousOn
      (fun p : ℝ × ℝ => fderivWithin ℝ
        (fun p : ℝ × ℝ => variation (fun z => α z p.2) (fun z => β z p.2) d p.1) strip p) strip :=
    hfd.continuousOn
  have := hcomp.comp_continuous hpt hmap
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp this
end DiplomPhysical.Pullback.ProtoR7
