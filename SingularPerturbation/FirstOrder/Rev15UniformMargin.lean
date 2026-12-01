import SingularPerturbation.FirstOrder.A1RightG2

open Set Filter
open Diplom
open scoped Topology ContDiff
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.JointCThree
open DiplomPhysical.Pullback.ProtoR38
open DiplomPhysical.Pullback.ProtoR39
open DiplomPhysical.Pullback.LayerSourceJet
namespace DiplomPhysical.Pullback.Rev15
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
structure StrictSideMargin (P : EquationData) (φm φp : ℝ → ℝ → ℝ) : Prop where
  left_strict : ∀ t, ∀ x ∈ Icc (-1 : ℝ) (P.x0 t), P.stateLo < φm x t ∧ φm x t < P.stateHi
  right_strict : ∀ t, ∀ x ∈ Icc (P.x0 t) 1, P.stateLo < φp x t ∧ φp x t < P.stateHi
theorem coordinate_mem_left (i : Inputs P φm φp p₀ E) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    coordinate (-1) P.x0 s t ∈ Icc (-1 : ℝ) (P.x0 t) := by
  have hx1 := (i.h.geometry.interface_inside t).1
  have hs0 : (0:ℝ) ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  simp only [coordinate, mem_Icc]
  constructor <;> nlinarith
theorem coordinate_mem_right (i : Inputs P φm φp p₀ E) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    coordinate 1 P.x0 s t ∈ Icc (P.x0 t) 1 := by
  have hx1 := (i.h.geometry.interface_inside t).2
  have hs0 : (0:ℝ) ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  simp only [coordinate, mem_Icc]
  constructor <;> nlinarith
theorem side_point_chart_left (i : Inputs P φm φp p₀ E) (t : ℝ) {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) (P.x0 t)) :
    ∃ s ∈ Icc (0 : ℝ) 1, coordinate (-1) P.x0 s t = x := by
  have hd : (0:ℝ) < P.x0 t - (-1) := by
    have := (i.h.geometry.interface_inside t).1
    linarith
  refine ⟨(x - (-1)) / (P.x0 t - (-1)), ⟨div_nonneg (by linarith [hx.1]) hd.le, ?_⟩, ?_⟩
  · rw [div_le_one hd]; linarith [hx.2]
  · have h1 : ((x - (-1)) / (P.x0 t - (-1))) * (P.x0 t - (-1)) = x - (-1) :=
      div_mul_cancel₀ _ hd.ne'
    simp only [coordinate]
    rw [h1]; ring
theorem side_point_chart_right (i : Inputs P φm φp p₀ E) (t : ℝ) {x : ℝ}
    (hx : x ∈ Icc (P.x0 t) 1) :
    ∃ s ∈ Icc (0 : ℝ) 1, coordinate 1 P.x0 s t = x := by
  have hd : P.x0 t - 1 < 0 := by
    have := (i.h.geometry.interface_inside t).2
    linarith
  refine ⟨(x - 1) / (P.x0 t - 1), ⟨div_nonneg_of_nonpos (by linarith [hx.2]) hd.le, ?_⟩, ?_⟩
  · rw [div_le_one_of_neg hd]; linarith [hx.1]
  · have h1 : ((x - 1) / (P.x0 t - 1)) * (P.x0 t - 1) = x - 1 :=
      div_mul_cancel₀ _ hd.ne
    simp only [coordinate]
    rw [h1]; ring
theorem uniform_margin_left (i : Inputs P φm φp p₀ E) (hsm : StrictSideMargin P φm φp) :
    ∃ η > 0, ∀ t, ∀ x ∈ Icc (-1 : ℝ) (P.x0 t),
      P.stateLo + η ≤ φm x t ∧ φm x t ≤ P.stateHi - η := by
  have hT : 0 < P.T := i.h.geometry.period_pos

  set F : ℝ → ℝ → ℝ := fun s t => φm (coordinate (-1) P.x0 s t) t with hF
  have hcont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ univ) := by
    have h3 := JointCThree.left_physical_c3 i.h i.hx i.sAm i.sfm i.hum
    have hc1 : ContinuousOn (Function.uncurry φm) (leftClosed P.x0) := h3.continuousOn
    have hcoord : Continuous (fun p : ℝ × ℝ => coordinate (-1) P.x0 p.1 p.2) := by
      have hxq : Continuous (fun q : ℝ × ℝ => P.x0 q.2) :=
        i.h.geometry.interface_continuous.comp continuous_snd
      unfold coordinate
      fun_prop
    have hpair : ContinuousOn (fun p : ℝ × ℝ => (coordinate (-1) P.x0 p.1 p.2, p.2))
        (Icc (0 : ℝ) 1 ×ˢ univ) := hcoord.continuousOn.prodMk continuousOn_snd
    have hmem : MapsTo (fun p : ℝ × ℝ => (coordinate (-1) P.x0 p.1 p.2, p.2))
        (Icc (0 : ℝ) 1 ×ˢ univ) (leftClosed P.x0) := by
      intro p hp
      have h := coordinate_mem_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
        (s := p.1) (t := p.2) i hp.1
      exact ⟨h.1, h.2⟩
    simpa only [Function.uncurry_apply_pair, Function.comp_def, hF] using hc1.comp hpair hmem
  have hper : ∀ s ∈ Icc (0 : ℝ) 1, Function.Periodic (fun t => F s t) P.T := by
    intro s hs t
    have hcoord : coordinate (-1) P.x0 s (t + P.T) = coordinate (-1) P.x0 s t := by
      simp only [coordinate, i.h.geometry.interface_periodic]
    have hmem := coordinate_mem_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      (s := s) (t := t) i hs
    have hφ : φm (coordinate (-1) P.x0 s t) (t + P.T) = φm (coordinate (-1) P.x0 s t) t :=
      i.h.periodic_m (coordinate (-1) P.x0 s t, t) ⟨hmem.1, hmem.2⟩
    simp only [hF, hcoord, hφ]

  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) P.T) := isCompact_Icc.prod isCompact_Icc
  have hne : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) P.T).Nonempty :=
    ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, hT.le⟩⟩⟩
  have hcontK : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) P.T) :=
    hcont.mono (fun p hp => ⟨hp.1, trivial⟩)
  obtain ⟨⟨sM, tM⟩, hMem, hMax⟩ := hK.exists_isMaxOn hne hcontK
  obtain ⟨⟨sm, tm⟩, hMemm, hMin⟩ := hK.exists_isMinOn hne hcontK
  have hxM := coordinate_mem_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    (s := sM) (t := tM) i hMem.1
  have hxm := coordinate_mem_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    (s := sm) (t := tm) i hMemm.1
  have hUp : 0 < P.stateHi - F sM tM := sub_pos.mpr (hsm.left_strict tM _ hxM).2
  have hLo : 0 < F sm tm - P.stateLo := sub_pos.mpr (hsm.left_strict tm _ hxm).1
  refine ⟨min (P.stateHi - F sM tM) (F sm tm - P.stateLo), lt_min hUp hLo, ?_⟩
  intro t x hx
  obtain ⟨s, hs, hcoord⟩ := side_point_chart_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (E := E) i t hx
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico hT t 0
  have ht : t - k • P.T ∈ Icc (0 : ℝ) P.T := ⟨hk.1, by simpa using hk.2.le⟩
  have hperEq : F s t = F s (t - k • P.T) := ((hper s hs).sub_zsmul_eq k).symm
  have hmax : F s (t - k • P.T) ≤ F sM tM := by
    have := hMax (a := (s, t - k • P.T)) ⟨hs, ht⟩; simpa using this
  have hmin : F sm tm ≤ F s (t - k • P.T) := by
    have := hMin (a := (s, t - k • P.T)) ⟨hs, ht⟩; simpa using this
  have hval : F s t = φm x t := by
    change φm (coordinate (-1) P.x0 s t) t = φm x t
    rw [hcoord]
  have hle : F sm tm ≤ F s t := by rw [hperEq]; exact hmin
  have hge : F s t ≤ F sM tM := by rw [hperEq]; exact hmax
  constructor
  · have h2 : P.stateLo + min (P.stateHi - F sM tM) (F sm tm - P.stateLo) ≤ F sm tm := by
      have := min_le_right (P.stateHi - F sM tM) (F sm tm - P.stateLo)
      linarith
    linarith [le_trans h2 hle, hval]
  · have h2 : F sM tM ≤ P.stateHi - min (P.stateHi - F sM tM) (F sm tm - P.stateLo) := by
      have := min_le_left (P.stateHi - F sM tM) (F sm tm - P.stateLo)
      linarith
    linarith [le_trans hge h2, hval]
theorem uniform_margin_right (i : Inputs P φm φp p₀ E) (hsm : StrictSideMargin P φm φp) :
    ∃ η > 0, ∀ t, ∀ x ∈ Icc (P.x0 t) 1,
      P.stateLo + η ≤ φp x t ∧ φp x t ≤ P.stateHi - η := by
  have hT : 0 < P.T := i.h.geometry.period_pos
  set F : ℝ → ℝ → ℝ := fun s t => φp (coordinate 1 P.x0 s t) t with hF
  have hcont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ univ) := by
    have h3 := JointCThree.right_physical_c3 i.h i.hx i.sAp i.sfp i.hup
    have hc1 : ContinuousOn (Function.uncurry φp) (rightClosed P.x0) := h3.continuousOn
    have hcoord : Continuous (fun p : ℝ × ℝ => coordinate 1 P.x0 p.1 p.2) := by
      have hxq : Continuous (fun q : ℝ × ℝ => P.x0 q.2) :=
        i.h.geometry.interface_continuous.comp continuous_snd
      unfold coordinate
      fun_prop
    have hpair : ContinuousOn (fun p : ℝ × ℝ => (coordinate 1 P.x0 p.1 p.2, p.2))
        (Icc (0 : ℝ) 1 ×ˢ univ) := hcoord.continuousOn.prodMk continuousOn_snd
    have hmem : MapsTo (fun p : ℝ × ℝ => (coordinate 1 P.x0 p.1 p.2, p.2))
        (Icc (0 : ℝ) 1 ×ˢ univ) (rightClosed P.x0) := by
      intro p hp
      have h := coordinate_mem_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
        (s := p.1) (t := p.2) i hp.1
      exact ⟨h.1, h.2⟩
    simpa only [Function.uncurry_apply_pair, Function.comp_def, hF] using hc1.comp hpair hmem
  have hper : ∀ s ∈ Icc (0 : ℝ) 1, Function.Periodic (fun t => F s t) P.T := by
    intro s hs t
    have hcoord : coordinate 1 P.x0 s (t + P.T) = coordinate 1 P.x0 s t := by
      simp only [coordinate, i.h.geometry.interface_periodic]
    have hmem := coordinate_mem_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      (s := s) (t := t) i hs
    have hφ : φp (coordinate 1 P.x0 s t) (t + P.T) = φp (coordinate 1 P.x0 s t) t :=
      i.h.periodic_p (coordinate 1 P.x0 s t, t) ⟨hmem.1, hmem.2⟩
    simp only [hF, hcoord, hφ]
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) P.T) := isCompact_Icc.prod isCompact_Icc
  have hne : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) P.T).Nonempty :=
    ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, hT.le⟩⟩⟩
  have hcontK : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) P.T) :=
    hcont.mono (fun p hp => ⟨hp.1, trivial⟩)
  obtain ⟨⟨sM, tM⟩, hMem, hMax⟩ := hK.exists_isMaxOn hne hcontK
  obtain ⟨⟨sm, tm⟩, hMemm, hMin⟩ := hK.exists_isMinOn hne hcontK
  have hxM := coordinate_mem_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    (s := sM) (t := tM) i hMem.1
  have hxm := coordinate_mem_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    (s := sm) (t := tm) i hMemm.1
  have hUp : 0 < P.stateHi - F sM tM := sub_pos.mpr (hsm.right_strict tM _ hxM).2
  have hLo : 0 < F sm tm - P.stateLo := sub_pos.mpr (hsm.right_strict tm _ hxm).1
  refine ⟨min (P.stateHi - F sM tM) (F sm tm - P.stateLo), lt_min hUp hLo, ?_⟩
  intro t x hx
  obtain ⟨s, hs, hcoord⟩ := side_point_chart_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (E := E) i t hx
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico hT t 0
  have ht : t - k • P.T ∈ Icc (0 : ℝ) P.T := ⟨hk.1, by simpa using hk.2.le⟩
  have hperEq : F s t = F s (t - k • P.T) := ((hper s hs).sub_zsmul_eq k).symm
  have hmax : F s (t - k • P.T) ≤ F sM tM := by
    have := hMax (a := (s, t - k • P.T)) ⟨hs, ht⟩; simpa using this
  have hmin : F sm tm ≤ F s (t - k • P.T) := by
    have := hMin (a := (s, t - k • P.T)) ⟨hs, ht⟩; simpa using this
  have hval : F s t = φp x t := by
    change φp (coordinate 1 P.x0 s t) t = φp x t
    rw [hcoord]
  have hle : F sm tm ≤ F s t := by rw [hperEq]; exact hmin
  have hge : F s t ≤ F sM tM := by rw [hperEq]; exact hmax
  constructor
  · have h2 : P.stateLo + min (P.stateHi - F sM tM) (F sm tm - P.stateLo) ≤ F sm tm := by
      have := min_le_right (P.stateHi - F sM tM) (F sm tm - P.stateLo)
      linarith
    linarith [le_trans h2 hle, hval]
  · have h2 : F sM tM ≤ P.stateHi - min (P.stateHi - F sM tM) (F sm tm - P.stateLo) := by
      have := min_le_left (P.stateHi - F sM tM) (F sm tm - P.stateLo)
      linarith
    linarith [le_trans hge h2, hval]
theorem uniform_margin_traces (i : Inputs P φm φp p₀ E) (hsm : StrictSideMargin P φm φp) :
    ∃ η > 0, (∀ t, ∀ x ∈ Icc (-1 : ℝ) (P.x0 t),
        P.stateLo + η ≤ φm x t ∧ φm x t ≤ P.stateHi - η) ∧
      (∀ t, ∀ x ∈ Icc (P.x0 t) 1, P.stateLo + η ≤ φp x t ∧ φp x t ≤ P.stateHi - η) := by
  obtain ⟨η₁, hη₁, h₁⟩ := uniform_margin_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (E := E) i hsm
  obtain ⟨η₂, hη₂, h₂⟩ := uniform_margin_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (E := E) i hsm
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, ?_, ?_⟩
  · intro t x hx
    have h := h₁ t x hx
    exact ⟨by linarith [min_le_left η₁ η₂], by linarith [min_le_left η₁ η₂]⟩
  · intro t x hx
    have h := h₂ t x hx
    exact ⟨by linarith [min_le_right η₁ η₂], by linarith [min_le_right η₁ η₂]⟩
end DiplomPhysical.Pullback.Rev15
