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
noncomputable def boxPath (V X : ℝ → ℝ) : ℝ → ((ℝ × ℝ) × ℝ) :=
  fun s => ((V s, X s), s)
theorem boxPath_hasDeriv {P : EquationData} {E : ℝ} {side : Side} {t : ℝ}
    {V X : ℝ → ℝ} {S : Set ℝ} {a v w : ℝ} {F : ((ℝ × ℝ) × ℝ) → ℝ}
    (hF : ContDiffOn ℝ 1 F (boxT P E side t))
    (hV : HasDerivWithinAt V v S a) (hX : HasDerivWithinAt X w S a) (ha : a ∈ S)
    (hmap : MapsTo (boxPath V X) S (boxT P E side t)) :
    HasDerivWithinAt (fun s => F (boxPath V X s))
      (pathDiff (boxT P E side t) v w F (boxPath V X a)) S a := by
  have hF' := ((hF.differentiableOn (by norm_num)) _ (hmap ha)).hasFDerivWithinAt
  have hpath : HasDerivWithinAt (boxPath V X) ((v, w), 1) S a := by
    exact (hV.prodMk hX).prodMk (hasDerivAt_id a).hasDerivWithinAt
  have H := hF'.comp_hasDerivWithinAt a hpath hmap
  have hval : fderivWithin ℝ F (boxT P E side t) (boxPath V X a) ((v, w), 1) =
      pathDiff (boxT P E side t) v w F (boxPath V X a) := by
    have hv : (((v, w), (1 : ℝ)) : (ℝ × ℝ) × ℝ) =
        v • (((1, 0), 0) : (ℝ × ℝ) × ℝ) + w • (((0, 1), 0) : (ℝ × ℝ) × ℝ) +
          (((0, 0), 1) : (ℝ × ℝ) × ℝ) := by ext <;> simp
    rw [hv, map_add, map_add, map_smul, map_smul]
    simp [pathDiff, jetAlong, direction, smul_eq_mul]
    ring
  rw [hval] at H
  exact H
theorem boxPath_jet1 {P : EquationData} {E : ℝ} {side : Side} {t : ℝ}
    {V X V1 X1 : ℝ → ℝ} {S : Set ℝ} {a : ℝ} {F : ((ℝ × ℝ) × ℝ) → ℝ}
    (hF : ContDiffOn ℝ 1 F (boxT P E side t))
    (hV : HasDerivWithinAt V (V1 a) S a) (hX : HasDerivWithinAt X (X1 a) S a) (ha : a ∈ S)
    (hmap : MapsTo (boxPath V X) S (boxT P E side t)) :
    HasDerivWithinAt (fun s => F (boxPath V X s))
      (pathJet1 (boxT P E side t) (V1 a) (X1 a) F (boxPath V X a)) S a := by
  simpa only [pathJet1] using boxPath_hasDeriv hF hV hX ha hmap
theorem boxPath_jet2 {P : EquationData} {E : ℝ} {side : Side} {t : ℝ}
    {V X V1 V2 X1 X2 : ℝ → ℝ} {S : Set ℝ} {a : ℝ} {F : ((ℝ × ℝ) × ℝ) → ℝ}
    (hF : ContDiffOn ℝ 2 F (boxT P E side t)) (hK : UniqueDiffOn ℝ (boxT P E side t))
    (hV : HasDerivWithinAt V (V1 a) S a) (hX : HasDerivWithinAt X (X1 a) S a)
    (hV1 : HasDerivWithinAt V1 (V2 a) S a) (hX1 : HasDerivWithinAt X1 (X2 a) S a) (ha : a ∈ S)
    (hmap : MapsTo (boxPath V X) S (boxT P E side t)) :
    HasDerivWithinAt (fun s => pathJet1 (boxT P E side t) (V1 s) (X1 s) F (boxPath V X s))
      (pathJet2 (boxT P E side t) (V1 a) (V2 a) (X1 a) (X2 a) F (boxPath V X a)) S a := by
  let K := boxT P E side t
  let U := jetAlong K ((1, 0), 0) 1 F
  let Y := jetAlong K ((0, 1), 0) 1 F
  let G := jetAlong K ((0, 0), 1) 1 F
  have hU : ContDiffOn ℝ 1 U K := contDiffOn_jetAlong (n := 1) (k := 1) hK (by
    norm_num
    exact hF)
  have hY : ContDiffOn ℝ 1 Y K := contDiffOn_jetAlong (n := 1) (k := 1) hK (by
    norm_num
    exact hF)
  have hG : ContDiffOn ℝ 1 G K := contDiffOn_jetAlong (n := 1) (k := 1) hK (by
    norm_num
    exact hF)
  have hU' := boxPath_hasDeriv (V := V) (X := X) hU hV hX ha hmap
  have hY' := boxPath_hasDeriv (V := V) (X := X) hY hV hX ha hmap
  have hG' := boxPath_hasDeriv (V := V) (X := X) hG hV hX ha hmap
  have H := ((hU'.mul hV1).add (hY'.mul hX1)).add hG'
  convert H using 1
  · funext s
    simp only [pathJet1, pathDiff, K, U, Y, G, Pi.add_apply, Pi.mul_apply]
  · simp only [pathJet2, pathDiff, K, U, Y, G, Pi.add_apply, Pi.mul_apply]
theorem boxPath_jet3 {P : EquationData} {E : ℝ} {side : Side} {t : ℝ}
    {V X V1 V2 V3 X1 X2 X3 : ℝ → ℝ} {S : Set ℝ} {a : ℝ} {F : ((ℝ × ℝ) × ℝ) → ℝ}
    (hF : ContDiffOn ℝ 4 F (boxT P E side t)) (hK : UniqueDiffOn ℝ (boxT P E side t))
    (hV : HasDerivWithinAt V (V1 a) S a) (hV1 : HasDerivWithinAt V1 (V2 a) S a)
    (hV2 : HasDerivWithinAt V2 (V3 a) S a)
    (hX : HasDerivWithinAt X (X1 a) S a) (hX1 : HasDerivWithinAt X1 (X2 a) S a)
    (hX2 : HasDerivWithinAt X2 (X3 a) S a) (ha : a ∈ S)
    (hmap : MapsTo (boxPath V X) S (boxT P E side t)) :
    HasDerivWithinAt (fun s => pathJet2 (boxT P E side t) (V1 s) (V2 s) (X1 s) (X2 s)
      F (boxPath V X s))
      (pathJet3 (boxT P E side t) (V1 a) (V2 a) (V3 a) (X1 a) (X2 a) (X3 a)
        F (boxPath V X a)) S a := by
  let K := boxT P E side t
  let U := jetAlong K ((1, 0), 0) 1 F
  let Y := jetAlong K ((0, 1), 0) 1 F
  let G := jetAlong K ((0, 0), 1) 1 F
  let UU := jetAlong K ((1, 0), 0) 1 U
  let XU := jetAlong K ((0, 1), 0) 1 U
  let EU := jetAlong K ((0, 0), 1) 1 U
  let UX := jetAlong K ((1, 0), 0) 1 Y
  let XX := jetAlong K ((0, 1), 0) 1 Y
  let EX := jetAlong K ((0, 0), 1) 1 Y
  let UE := jetAlong K ((1, 0), 0) 1 G
  let XE := jetAlong K ((0, 1), 0) 1 G
  let EE := jetAlong K ((0, 0), 1) 1 G
  have hC (v : (ℝ × ℝ) × ℝ) (H : ((ℝ × ℝ) × ℝ) → ℝ) (hn : ContDiffOn ℝ 2 H K) :
      ContDiffOn ℝ 1 (jetAlong K v 1 H) K :=
    contDiffOn_jetAlong (n := 1) (k := 1) hK (by norm_num; exact hn)
  have hUU : ContDiffOn ℝ 1 UU K := by
    apply hC
    exact contDiffOn_jetAlong (n := 1) (k := 2) hK (by norm_num; exact hF.of_le (by norm_num))
  have hXU : ContDiffOn ℝ 1 XU K := by
    apply hC
    exact contDiffOn_jetAlong (n := 1) (k := 2) hK (by norm_num; exact hF.of_le (by norm_num))
  have hEU : ContDiffOn ℝ 1 EU K := by
    apply hC
    exact contDiffOn_jetAlong (n := 1) (k := 2) hK (by norm_num; exact hF.of_le (by norm_num))
  have hUX : ContDiffOn ℝ 1 UX K := by
    apply hC
    exact contDiffOn_jetAlong (n := 1) (k := 2) hK (by norm_num; exact hF.of_le (by norm_num))
  have hXX : ContDiffOn ℝ 1 XX K := by
    apply hC
    exact contDiffOn_jetAlong (n := 1) (k := 2) hK (by norm_num; exact hF.of_le (by norm_num))
  have hEX : ContDiffOn ℝ 1 EX K := by
    apply hC
    exact contDiffOn_jetAlong (n := 1) (k := 2) hK (by norm_num; exact hF.of_le (by norm_num))
  have hUE : ContDiffOn ℝ 1 UE K := by
    apply hC
    exact contDiffOn_jetAlong (n := 1) (k := 2) hK (by norm_num; exact hF.of_le (by norm_num))
  have hXE : ContDiffOn ℝ 1 XE K := by
    apply hC
    exact contDiffOn_jetAlong (n := 1) (k := 2) hK (by norm_num; exact hF.of_le (by norm_num))
  have hEE : ContDiffOn ℝ 1 EE K := by
    apply hC
    exact contDiffOn_jetAlong (n := 1) (k := 2) hK (by norm_num; exact hF.of_le (by norm_num))
  have hU : ContDiffOn ℝ 1 U K := contDiffOn_jetAlong (n := 1) (k := 1) hK (by
    norm_num; exact hF.of_le (by norm_num))
  have hY : ContDiffOn ℝ 1 Y K := contDiffOn_jetAlong (n := 1) (k := 1) hK (by
    norm_num; exact hF.of_le (by norm_num))
  have hG : ContDiffOn ℝ 1 G K := contDiffOn_jetAlong (n := 1) (k := 1) hK (by
    norm_num; exact hF.of_le (by norm_num))
  have hd (H : ((ℝ × ℝ) × ℝ) → ℝ) (hH : ContDiffOn ℝ 1 H K) :=
    boxPath_hasDeriv (V := V) (X := X) hH hV hX ha hmap
  have hUU' := hd UU hUU
  have hXU' := hd XU hXU
  have hEU' := hd EU hEU
  have hUX' := hd UX hUX
  have hXX' := hd XX hXX
  have hEX' := hd EX hEX
  have hUE' := hd UE hUE
  have hXE' := hd XE hXE
  have hEE' := hd EE hEE
  have hU' := hd U hU
  have hY' := hd Y hY
  have hG' := hd G hG
  have hA := (((hUU'.mul hV1).add (hXU'.mul hX1)).add hEU').mul hV1
  have hA' := hA.add (hU'.mul hV2)
  have hB := (((hUX'.mul hV1).add (hXX'.mul hX1)).add hEX').mul hX1
  have hB' := hB.add (hY'.mul hX2)
  have hC' := ((hUE'.mul hV1).add (hXE'.mul hX1)).add hEE'
  have H := (hA'.add hB').add hC'
  convert H using 1
  · funext s
    simp only [pathJet2, pathDiff, K, U, Y, G, UU, XU, EU, UX, XX, EX, UE, XE, EE,
      Pi.add_apply, Pi.mul_apply]
  · simp only [pathJet3, pathDiff, K, U, Y, G, UU, XU, EU, UX, XX, EX, UE, XE, EE,
      Pi.add_apply, Pi.mul_apply, Pi.smul_apply]
    ring
end Rev128SecondOrderBarrier
