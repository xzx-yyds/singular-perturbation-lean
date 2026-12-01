import SingularPerturbation.ClosedSideTaylor
import SingularPerturbation.SecondOrder.Rev128SecQ1BarOuterExact
import SingularPerturbation.SecondOrder.Rev128SecQ1BarPathJetBase

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularSideSolver DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.SideJets ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
theorem iteratedDerivWithin_eq_jetAlong
    {K : Set T} {S : Set ℝ} {ι : ℝ → T} {v : T} {n : ℕ} {F : T → ℝ}
    (hK : UniqueDiffOn ℝ K) (hF : ContDiffOn ℝ n F K)
    (hdir : ∀ (G : T → ℝ), ContDiffOn ℝ 1 G K → ∀ z ∈ S,
      direction K G v (ι z) = derivWithin (fun y => G (ι y)) S z) :
    ∀ z ∈ S, iteratedDerivWithin n (fun y => F (ι y)) S z = jetAlong K v n F (ι z) := by
  induction n generalizing F with
  | zero => intro z hz; rfl
  | succ n ih =>
      intro z hz
      rw [iteratedDerivWithin_succ]
      have hFn : ContDiffOn ℝ n F K := hF.of_le (by exact_mod_cast Nat.le_succ n)
      have hder : ContDiffOn ℝ n (direction K F v) K := direction_smooth hK hF v
      rw [derivWithin_congr (fun y hy => ih hFn y hy) (ih hFn z hz)]
      exact (hdir _ (contDiffOn_jetAlong hK (k := 1) (by simpa using hF)) z hz).symm
theorem taylor_three_slot
    {K : Set T} {S : Set ℝ} {ι : ℝ → T} {v : T} {F : T → ℝ} {a : ℝ}
    (hS : Convex ℝ S) (ha : a ∈ S) (hK : UniqueDiffOn ℝ K)
    (hF : ContDiffOn ℝ 3 F K) (hι : ContDiffOn ℝ 3 ι S) (hmap : MapsTo ι S K)
    (hdir : ∀ (G : T → ℝ), ContDiffOn ℝ 1 G K → ∀ z ∈ S,
      direction K G v (ι z) = derivWithin (fun y => G (ι y)) S z) :
    Tendsto (fun b => (F (ι b) - (F (ι a) + (b - a) * jetAlong K v 1 F (ι a) +
      (b - a) ^ 2 / 2 * jetAlong K v 2 F (ι a) +
      (b - a) ^ 3 / 6 * jetAlong K v 3 F (ι a))) / (b - a) ^ 3)
      (𝓝[S] a) (𝓝 0) := by
  have H := Real.taylor_tendsto (f := fun y => F (ι y)) (x₀ := a) (n := 3) hS ha
    (hF.comp hι hmap)
  refine H.congr' ?_
  filter_upwards [] with b
  rw [taylor_three_eval]
  have h1 := iteratedDerivWithin_eq_jetAlong (n := 1) hK (hF.of_le (by norm_num)) hdir a ha
  have h2 := iteratedDerivWithin_eq_jetAlong (n := 2) hK (hF.of_le (by norm_num)) hdir a ha
  have h3 := iteratedDerivWithin_eq_jetAlong (n := 3) hK hF hdir a ha
  rw [h1, h2, h3]
theorem direction_boxT_u {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    {side : Side} {t u x : ℝ} {F : ((ℝ × ℝ) × ℝ) → ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (hF : ContDiffOn ℝ 1 F (boxT P E side t))
    (hu : u ∈ Icc P.stateLo P.stateHi) (hx : x ∈ sideInterval P side t) :
    direction (boxT P E side t) F ((1, 0), 0) ((u, x), 0) =
      derivWithin (fun z => F ((z, x), 0)) (Icc P.stateLo P.stateHi) u := by
  have hE : 0 < E := i.toInputs.hE
  have hmem : ((u, x), (0 : ℝ)) ∈ boxT P E side t := ⟨⟨hu, hx⟩, ⟨le_rfl, hE.le⟩⟩
  have hL := ((hF.differentiableOn (by norm_num)) _ hmem).hasFDerivWithinAt
  have hc := hL.comp_hasDerivWithinAt (x := u) (f := fun z : ℝ => ((z, x), (0 : ℝ)))
    (((hasDerivAt_id u).prodMk (hasDerivAt_const u x)).prodMk
      (hasDerivAt_const u (0 : ℝ))).hasDerivWithinAt
    (fun z hz => ⟨⟨hz, hx⟩, ⟨le_rfl, hE.le⟩⟩)
  exact (hc.derivWithin (uniqueDiffOn_Icc (stateLo_lt_stateHi i) u hu)).symm
theorem direction_boxT_x {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    {side : Side} {t u x : ℝ} {F : ((ℝ × ℝ) × ℝ) → ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (hF : ContDiffOn ℝ 1 F (boxT P E side t))
    (hu : u ∈ Icc P.stateLo P.stateHi) (hx : x ∈ sideInterval P side t) :
    direction (boxT P E side t) F ((0, 1), 0) ((u, x), 0) =
      derivWithin (fun z => F ((u, z), 0)) (sideInterval P side t) x := by
  have hE : 0 < E := i.toInputs.hE
  have hmem : ((u, x), (0 : ℝ)) ∈ boxT P E side t := ⟨⟨hu, hx⟩, ⟨le_rfl, hE.le⟩⟩
  have hL := ((hF.differentiableOn (by norm_num)) _ hmem).hasFDerivWithinAt
  have hc := hL.comp_hasDerivWithinAt (x := x) (f := fun z : ℝ => ((u, z), (0 : ℝ)))
    (((hasDerivAt_const x u).prodMk (hasDerivAt_id x)).prodMk
      (hasDerivAt_const x (0 : ℝ))).hasDerivWithinAt
    (fun z hz => ⟨⟨hu, hz⟩, ⟨le_rfl, hE.le⟩⟩)
  exact (hc.derivWithin
    (sideInterval_uniqueDiff i.toInputs.h.geometry.interface_inside side t x hx)).symm
theorem direction_boxT_e {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    {side : Side} {t u x : ℝ} {F : ((ℝ × ℝ) × ℝ) → ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (hF : ContDiffOn ℝ 1 F (boxT P E side t))
    (hu : u ∈ Icc P.stateLo P.stateHi) (hx : x ∈ sideInterval P side t) :
    direction (boxT P E side t) F ((0, 0), 1) ((u, x), 0) =
      derivWithin (fun z => F ((u, x), z)) (Icc 0 E) 0 := by
  have hE : 0 < E := i.toInputs.hE
  have hmem : ((u, x), (0 : ℝ)) ∈ boxT P E side t := ⟨⟨hu, hx⟩, ⟨le_rfl, hE.le⟩⟩
  have hL := ((hF.differentiableOn (by norm_num)) _ hmem).hasFDerivWithinAt
  have hc := hL.comp_hasDerivWithinAt (x := (0 : ℝ)) (f := fun z : ℝ => ((u, x), z))
    ((hasDerivAt_const (0 : ℝ) (u, x)).prodMk (hasDerivAt_id (0 : ℝ))).hasDerivWithinAt
    (fun z hz => ⟨⟨hu, hx⟩, hz⟩)
  exact (hc.derivWithin (uniqueDiffOn_Icc hE 0 ⟨le_rfl, hE.le⟩)).symm
end Rev128SecondOrderBarrier
