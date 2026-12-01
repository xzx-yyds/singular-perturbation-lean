import SingularPerturbation.SecondOrder.Rev128SecQ1Decay

set_option autoImplicit false
open Set Filter
open MeasureTheory
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.HalfLineResponse
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {Qm Qp : Field} {q q' : ℝ}
theorem Q1_bridge_of_solves_plus (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (q : DiplomPhysical.Pullback.FirstMatch.Fixed P φm φp p₀ Qm Qp) (t : ℝ)
    {Q1 V1 : ℝ → ℝ}
    (hQ1 : ∀ z, 0 ≤ z → HasDerivWithinAt Q1 (V1 z) (Ici 0) z)
    (hV1 : ∀ z, 0 ≤ z → HasDerivWithinAt V1
      (DiplomPhysical.Pullback.FirstMatch.layerAx P.Ap (Icc P.stateLo P.stateHi) P.x0 φp Qp z t
          * Q1 z
        + DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp z t * V1 z
        + DiplomPhysical.Pullback.FirstMatch.Hp P E φp Qp z t) (Ici 0) z)
    (h0 : Q1 0 = - regular1 P φm φp E .plus (P.x0 t) t)
    (lQ1 : Tendsto Q1 atTop (𝓝 0)) (lV1 : Tendsto V1 atTop (𝓝 0)) :
    ∀ z, 0 ≤ z → Q1 z = fixedLayer1 P φm φp Qm Qp E .plus z t
      - p1 P φm φp Qm Qp E t * familyP (Q0cand P φm φp .plus) z t (p₀ t) := by
  obtain ⟨A, hA, hcap⟩ := layerA_bound_plus i q
  have hm := DiplomPhysical.Pullback.FirstMatch.physical_first_order_of_fixed i.toInputs q
  dsimp only at hm
  obtain ⟨Cdec, hCdec, kdec, hkdec, hdec⟩ := hm.decay
  obtain ⟨Cy, κy, hCy, hκy, hydec⟩ := pDeriv_Q0_decay_p0_plus i t
  set y : ℝ → ℝ := fun z => familyP (Q0cand P φm φp .plus) z t (p₀ t) with hydef
  set Yp : ℝ → ℝ := fun z => DiplomPhysical.Pullback.HalfLineResponse.outwardY
    (DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp)
    (DiplomPhysical.Pullback.FirstMatch.Hp P E φp Qp)
    (DiplomPhysical.Pullback.ProtoR12.dPlus P φm φp Qm Qp E) z t with hYpdef
  set Wp : ℝ → ℝ := fun z => DiplomPhysical.Pullback.HalfLineResponse.outwardV
    (DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp)
    (DiplomPhysical.Pullback.FirstMatch.Hp P E φp Qp)
    (DiplomPhysical.Pullback.ProtoR12.dPlus P φm φp Qm Qp E) z t with hWpdef
  set W : ℝ → ℝ := fun z => Yp z - p1 P φm φp Qm Qp E t * y z with hWdef
  set W' : ℝ → ℝ := fun z => Wp z - p1 P φm φp Qm Qp E t
    * (DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp z t * y z) with hW'def

  have hYp_eq : ∀ z, Yp z = fixedLayer1 P φm φp Qm Qp E .plus z t := by
    intro z
    simp only [hYpdef, fixedLayer1, DiplomPhysical.Pullback.ProtoR23.QlayP]

  have hy : ∀ z, 0 ≤ z → HasDerivWithinAt (fun w => familyP (Q0cand P φm φp .plus) w t (p₀ t))
      (DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp z t
        * familyP (Q0cand P φm φp .plus) z t (p₀ t)) (Ici 0) z :=
    fun z hz => pDeriv_Q0_jet_p0_plus i q t hz

  have hW : ∀ z, 0 ≤ z → HasDerivWithinAt W (W' z) (Ici 0) z := by
    intro z hz
    have h1 : HasDerivWithinAt (fun w => Yp w) (Wp z) (Ici 0) z := (hm.plus.spatial t z hz).1
    have h2 : HasDerivWithinAt (fun w => p1 P φm φp Qm Qp E t * y w)
        (p1 P φm φp Qm Qp E t
          * (DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp z t * y z))
        (Ici 0) z := (hy z hz).const_mul _
    exact h1.sub h2
  have hW' : ∀ z, 0 ≤ z → HasDerivWithinAt W'
      (DiplomPhysical.Pullback.FirstMatch.layerAx P.Ap (Icc P.stateLo P.stateHi) P.x0 φp Qp z t
          * W z
        + DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp z t * W' z
        + DiplomPhysical.Pullback.FirstMatch.Hp P E φp Qp z t) (Ici 0) z := by
    intro z hz
    have h1 : HasDerivWithinAt (fun w => Wp w)
        (DiplomPhysical.Pullback.FirstMatch.layerAx P.Ap (Icc P.stateLo P.stateHi) P.x0 φp Qp z t
            * Yp z
          + DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp z t * Wp z
          + DiplomPhysical.Pullback.FirstMatch.Hp P E φp Qp z t) (Ici 0) z :=
      (hm.plus.spatial t z hz).2
    have h2 : HasDerivWithinAt
        (fun w => DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp w t * y w)
        (DiplomPhysical.Pullback.FirstMatch.layerAx P.Ap (Icc P.stateLo P.stateHi) P.x0 φp Qp z t
            * y z
          + DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp z t
            * (DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp z t * y z))
        (Ici 0) z :=
      (layerA_dx_plus i q t hz).mul (hy z hz)
    have h3 : HasDerivWithinAt
        (fun w => p1 P φm φp Qm Qp E t
          * (DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp w t * y w))
        (p1 P φm φp Qm Qp E t
          * (DiplomPhysical.Pullback.FirstMatch.layerAx P.Ap (Icc P.stateLo P.stateHi)
                P.x0 φp Qp z t * y z
            + DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp z t
              * (DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp z t * y z)))
        (Ici 0) z :=
      h2.const_mul _
    have hmain := h1.sub h3
    have hfun : W' = fun w => Wp w - p1 P φm φp Qm Qp E t
        * (DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp w t * y w) := rfl
    have hval : (DiplomPhysical.Pullback.FirstMatch.layerAx P.Ap (Icc P.stateLo P.stateHi)
          P.x0 φp Qp z t * Yp z
        + DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp z t * Wp z
        + DiplomPhysical.Pullback.FirstMatch.Hp P E φp Qp z t)
        - p1 P φm φp Qm Qp E t
          * (DiplomPhysical.Pullback.FirstMatch.layerAx P.Ap (Icc P.stateLo P.stateHi)
                P.x0 φp Qp z t * y z
            + DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp z t
              * (DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp z t * y z))
        = DiplomPhysical.Pullback.FirstMatch.layerAx P.Ap (Icc P.stateLo P.stateHi)
            P.x0 φp Qp z t * W z
          + DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp z t * W' z
          + DiplomPhysical.Pullback.FirstMatch.Hp P E φp Qp z t := by
      simp only [hWdef, hfun]
      ring
    rw [hfun, ← hval]
    exact hmain

  have lW : Tendsto W atTop (𝓝 0) := by
    refine tendsto_zero_of_abs_exp_bound_atTop (C := Cdec + |p1 P φm φp Qm Qp E t| * Cy)
      (κ := min kdec κy) (lt_min hkdec hκy) ?_
    intro z hz
    have h1s : |Yp z| + |Wp z| ≤ Cdec * Real.exp (-kdec * |z|) := (hdec t z).2 hz
    have h2 := hydec z hz
    have hyabs : |y z| ≤ Cy * Real.exp (-κy * |z|) := by
      simpa only [hydef] using h2
    rw [hWdef]
    have hsplit : |Yp z - p1 P φm φp Qm Qp E t * y z|
        ≤ |Yp z| + |p1 P φm φp Qm Qp E t| * |y z| := by
      calc |Yp z - p1 P φm φp Qm Qp E t * y z|
          = |Yp z + -(p1 P φm φp Qm Qp E t * y z)| := by ring_nf
        _ ≤ |Yp z| + |-(p1 P φm φp Qm Qp E t * y z)| := abs_add_le _ _
        _ = |Yp z| + |p1 P φm φp Qm Qp E t| * |y z| := by
            rw [abs_neg, abs_mul]
    have hkmin : ∀ (a b : ℝ), 0 < a → 0 < b →
        Real.exp (-a * |z|) ≤ Real.exp (-(min a b) * |z|) := by
      intro a b _ _
      apply Real.exp_le_exp.mpr
      have hle : min a b ≤ a := min_le_left _ _
      nlinarith [abs_nonneg z]
    have hkmin' : ∀ (a b : ℝ), 0 < a → 0 < b →
        Real.exp (-b * |z|) ≤ Real.exp (-(min a b) * |z|) := by
      intro a b _ _
      apply Real.exp_le_exp.mpr
      have hle : min a b ≤ b := min_le_right _ _
      nlinarith [abs_nonneg z]
    have e1 : |Yp z| ≤ Cdec * Real.exp (-(min kdec κy) * |z|) := by
      have h2 : |Yp z| ≤ Cdec * Real.exp (-kdec * |z|) := by
        linarith [h1s, abs_nonneg (Wp z)]
      exact h2.trans (mul_le_mul_of_nonneg_left (hkmin kdec κy hkdec hκy) hCdec.le)
    have e2 : |p1 P φm φp Qm Qp E t| * |y z|
        ≤ |p1 P φm φp Qm Qp E t| * Cy * Real.exp (-(min kdec κy) * |z|) := by
      have h3 : |y z| ≤ Cy * Real.exp (-(min kdec κy) * |z|) :=
        hyabs.trans (mul_le_mul_of_nonneg_left (hkmin' kdec κy hkdec hκy) hCy.le)
      calc |p1 P φm φp Qm Qp E t| * |y z|
          ≤ |p1 P φm φp Qm Qp E t| * (Cy * Real.exp (-(min kdec κy) * |z|)) :=
            mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
        _ = |p1 P φm φp Qm Qp E t| * Cy * Real.exp (-(min kdec κy) * |z|) := by ring
    calc |Yp z - p1 P φm φp Qm Qp E t * y z| ≤ |Yp z| + |p1 P φm φp Qm Qp E t| * |y z| := hsplit
      _ ≤ Cdec * Real.exp (-(min kdec κy) * |z|)
            + |p1 P φm φp Qm Qp E t| * Cy * Real.exp (-(min kdec κy) * |z|) := add_le_add e1 e2
      _ = (Cdec + |p1 P φm φp Qm Qp E t| * Cy) * Real.exp (-(min kdec κy) * |z|) := by ring
  have lW' : Tendsto W' atTop (𝓝 0) := by
    refine tendsto_zero_of_abs_exp_bound_atTop
      (C := Cdec + |p1 P φm φp Qm Qp E t| * (A * Cy))
      (κ := min kdec κy) (lt_min hkdec hκy) ?_
    intro z hz
    have h1s : |Yp z| + |Wp z| ≤ Cdec * Real.exp (-kdec * |z|) := (hdec t z).2 hz
    have h2 := hydec z hz
    rw [hW'def]
    have hsplit : |Wp z - p1 P φm φp Qm Qp E t
        * (DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp z t * y z)|
        ≤ |Wp z| + |p1 P φm φp Qm Qp E t| * (A * |y z|) := by
      calc |Wp z - p1 P φm φp Qm Qp E t
            * (DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp z t * y z)|
          = |Wp z + -(p1 P φm φp Qm Qp E t
              * (DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp z t * y z))| := by
              ring_nf
        _ ≤ |Wp z| + |-(p1 P φm φp Qm Qp E t
              * (DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp z t * y z))| :=
            abs_add_le _ _
        _ = |Wp z| + |p1 P φm φp Qm Qp E t
              * (DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp z t * y z)| := by
            rw [abs_neg]
        _ ≤ |Wp z| + |p1 P φm φp Qm Qp E t| * (A * |y z|) := by
            have h3 : |DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp z t * y z|
                ≤ A * |y z| := by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (hcap t z hz) (abs_nonneg _)
            have h4 := abs_mul (p1 P φm φp Qm Qp E t)
              (DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp z t * y z)
            calc |Wp z| + |p1 P φm φp Qm Qp E t
                  * (DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp z t * y z)|
                = |Wp z| + |p1 P φm φp Qm Qp E t|
                  * |DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp z t * y z| := by
                  rw [h4]
              _ ≤ |Wp z| + |p1 P φm φp Qm Qp E t| * (A * |y z|) := by gcongr
    have hkmin : Real.exp (-κy * |z|) ≤ Real.exp (-(min kdec κy) * |z|) := by
      apply Real.exp_le_exp.mpr
      have hle : min kdec κy ≤ κy := min_le_right _ _
      nlinarith [abs_nonneg z]
    have hkminm : Real.exp (-kdec * |z|) ≤ Real.exp (-(min kdec κy) * |z|) := by
      apply Real.exp_le_exp.mpr
      have hle : min kdec κy ≤ kdec := min_le_left _ _
      nlinarith [abs_nonneg z]
    have e1 : |Wp z| ≤ Cdec * Real.exp (-(min kdec κy) * |z|) := by
      have h2 : |Wp z| ≤ Cdec * Real.exp (-kdec * |z|) := by
        linarith [h1s, abs_nonneg (Yp z)]
      exact h2.trans (mul_le_mul_of_nonneg_left hkminm hCdec.le)
    have e2 : |p1 P φm φp Qm Qp E t| * (A * |y z|)
        ≤ |p1 P φm φp Qm Qp E t| * (A * Cy) * Real.exp (-(min kdec κy) * |z|) := by
      have h3 : A * |y z| ≤ A * (Cy * Real.exp (-(min kdec κy) * |z|)) := by
        refine mul_le_mul_of_nonneg_left ?_ hA
        exact h2.trans (mul_le_mul_of_nonneg_left hkmin hCy.le)
      calc |p1 P φm φp Qm Qp E t| * (A * |y z|)
          ≤ |p1 P φm φp Qm Qp E t| * (A * (Cy * Real.exp (-(min kdec κy) * |z|))) :=
            mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
        _ = |p1 P φm φp Qm Qp E t| * (A * Cy) * Real.exp (-(min kdec κy) * |z|) := by ring
    calc |Wp z - p1 P φm φp Qm Qp E t
          * (DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp z t * y z)|
        ≤ |Wp z| + |p1 P φm φp Qm Qp E t| * (A * |y z|) := hsplit
      _ ≤ Cdec * Real.exp (-(min kdec κy) * |z|)
            + |p1 P φm φp Qm Qp E t| * (A * Cy) * Real.exp (-(min kdec κy) * |z|) :=
          add_le_add e1 e2
      _ = (Cdec + |p1 P φm φp Qm Qp E t| * (A * Cy))
            * Real.exp (-(min kdec κy) * |z|) := by ring

  have hy0 : y 0 = 1 := familyP_zero_at_p0_plus i t
  have hWp0 : W 0 = Q1 0 := by
    have hanchor : Yp 0 = p1 P φm φp Qm Qp E t
        - DiplomPhysical.Pullback.FirstMatch.Vp P E φp t := by
      have h2 : DiplomPhysical.Pullback.FirstMatch.Vp P E φp t
          + DiplomPhysical.Pullback.HalfLineResponse.outwardY
            (DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp)
            (DiplomPhysical.Pullback.FirstMatch.Hp P E φp Qp)
            (DiplomPhysical.Pullback.ProtoR12.dPlus P φm φp Qm Qp E) 0 t
          = p1 P φm φp Qm Qp E t := by
        rw [DiplomPhysical.Pullback.ProtoR12.dPlus_eq]
        exact (hm.values t).2
      have h3 : Yp 0 = DiplomPhysical.Pullback.HalfLineResponse.outwardY
            (DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp)
            (DiplomPhysical.Pullback.FirstMatch.Hp P E φp Qp)
            (DiplomPhysical.Pullback.ProtoR12.dPlus P φm φp Qm Qp E) 0 t := by
        rw [hYpdef]
      rw [h3]
      linarith
    have hb : Yp 0 - p1 P φm φp Qm Qp E t * y 0
        = -regular1 P φm φp E .plus (P.x0 t) t := by
      rw [hanchor, hy0]
      have hreg : -regular1 P φm φp E .plus (P.x0 t) t
          = -(DiplomPhysical.Pullback.FirstMatch.Vp P E φp t) := rfl
      rw [hreg]
      ring
    simp only [hWdef]
    rw [hb, h0]

  have hsubfun : (fun x : ℝ => Q1 x - W x) = (Q1 - W) := by
    funext x
    rfl
  have hsubfun' : (fun x : ℝ => V1 x - W' x) = (V1 - W') := by
    funext x
    rfl
  have hZ : ∀ z, 0 ≤ z → HasDerivWithinAt (Q1 - W) (V1 z - W' z) (Ici 0) z := by
    intro z hz
    exact (hQ1 z hz).sub (hW z hz)
  have hZ' : ∀ z, 0 ≤ z → HasDerivWithinAt (V1 - W')
      (DiplomPhysical.Pullback.FirstMatch.layerAx P.Ap (Icc P.stateLo P.stateHi) P.x0 φp Qp z t
          * (Q1 - W) z
        + DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp z t * (V1 - W') z)
      (Ici 0) z := by
    intro z hz
    have h := (hV1 z hz).sub (hW' z hz)
    have hval : (DiplomPhysical.Pullback.FirstMatch.layerAx P.Ap (Icc P.stateLo P.stateHi)
          P.x0 φp Qp z t * Q1 z
        + DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp z t * V1 z
        + DiplomPhysical.Pullback.FirstMatch.Hp P E φp Qp z t)
        - (DiplomPhysical.Pullback.FirstMatch.layerAx P.Ap (Icc P.stateLo P.stateHi)
            P.x0 φp Qp z t * W z
          + DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp z t * W' z
          + DiplomPhysical.Pullback.FirstMatch.Hp P E φp Qp z t)
        = DiplomPhysical.Pullback.FirstMatch.layerAx P.Ap (Icc P.stateLo P.stateHi)
            P.x0 φp Qp z t * (Q1 - W) z
          + DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp z t * (V1 - W') z := by
      simp only [Pi.sub_apply]
      ring
    rw [hval] at h
    exact h
  have lZ : Tendsto (Q1 - W) atTop (𝓝 0) := by
    have h := lQ1.sub lW
    rw [sub_zero, hsubfun] at h
    exact h
  have lZ' : Tendsto (V1 - W') atTop (𝓝 0) := by
    have h := lV1.sub lW'
    rw [sub_zero, hsubfun'] at h
    exact h
  have hZ0 : (Q1 - W) 0 = 0 := by
    simp only [Pi.sub_apply]
    rw [hWp0]
    ring
  have key := homogeneous_zero_of_decay
    (b := fun z => DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp z t)
    (bx := fun z => DiplomPhysical.Pullback.FirstMatch.layerAx P.Ap (Icc P.stateLo P.stateHi)
      P.x0 φp Qp z t)
    (y := Q1 - W) (v := V1 - W') (A := A)
    (fun z hz => hcap t z hz) (fun z hz => layerA_dx_plus i q t hz) hZ hZ' hZ0 lZ lZ'
  intro z hz
  have hzero : (Q1 - W) z = 0 := (key z hz).1
  rw [Pi.sub_apply] at hzero
  have hWz : W z = Yp z - p1 P φm φp Qm Qp E t * y z := by simp only [hWdef]
  rw [hWz, hYp_eq z] at hzero
  linarith
end Rev128SecondOrderBarrier
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {Qm Qp : Field} {q q' : ℝ}
theorem Q1_bridge_fixed_plus (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q)
    (hq' : 0 < q') (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t)
    {r : ℝ} (hr : r ≤ min (q / 2) (q' / 2)) (hr0 : 0 < r)
    (qf : DiplomPhysical.Pullback.FirstMatch.Fixed P φm φp p₀ Qm Qp) {C k : ℝ} (hC : 0 ≤ C)
    (hk : 0 < k)
    (t : ℝ)
    (hbd : ∀ s ξ, 0 ≤ ξ → |HfamP P φm φp q q' E (p₀ t) ξ s| ≤ C * Real.exp (-k * ξ)) :
    ∀ z, 0 ≤ z → fixedLayer1 P φm φp Qm Qp E .plus z t
      = Q1R P φm φp q q' E (p₀ t) z t
        + p1 P φm φp Qm Qp E t * familyP (Q0cand P φm φp .plus) z t (p₀ t) := by
  have h := sideFacts_plus i hq hq' hgap (p₀ t)
  obtain ⟨-, -, -, -, hjet⟩ := DiplomPhysical.Pullback.HalfLineResponse.outward_jet
    h.coeff.cont h.rhs.cont (dOneP_continuous i hq hq' hgap (p₀ t)) h.coeff.per h.rhs.per
    (dOneP_periodic i hq hq' hgap (p₀ t)) h.dx hk (B := C) (k := k) hbd
  obtain ⟨C', hC', l, hl, hb⟩ := Q1R_decay (C := C) (k := k) i hq hq' hgap (p₀ t) hC hk hbd
  have lQ1 : Tendsto (fun z => Q1R P φm φp q q' E (p₀ t) z t) atTop (𝓝 0) := by
    refine tendsto_zero_of_abs_exp_bound_atTop (C := C') hl (fun z hz => ?_)
    have h2 := hb t z hz
    have h3 : |Q1R P φm φp q q' E (p₀ t) z t| ≤ C' * Real.exp (-l * |z|) := by
      calc |Q1R P φm φp q q' E (p₀ t) z t|
          ≤ |Q1R P φm φp q q' E (p₀ t) z t|
            + |DiplomPhysical.Pullback.HalfLineResponse.outwardV (Q1coefR P φm φp q q' (p₀ t))
                (HfamP P φm φp q q' E (p₀ t)) (dOneP P φm φp E) z t| :=
            le_add_of_nonneg_right (abs_nonneg _)
        _ ≤ C' * Real.exp (-l * |z|) := h2
    rw [abs_of_nonneg hz] at h3 ⊢
    exact h3
  have lV1 : Tendsto (fun z => DiplomPhysical.Pullback.HalfLineResponse.outwardV
      (Q1coefR P φm φp q q' (p₀ t)) (HfamP P φm φp q q' E (p₀ t)) (dOneP P φm φp E) z t)
      atTop (𝓝 0) := by
    refine tendsto_zero_of_abs_exp_bound_atTop (C := C') hl (fun z hz => ?_)
    have h2 := hb t z hz
    have h3 : |DiplomPhysical.Pullback.HalfLineResponse.outwardV (Q1coefR P φm φp q q' (p₀ t))
        (HfamP P φm φp q q' E (p₀ t)) (dOneP P φm φp E) z t| ≤ C' * Real.exp (-l * |z|) := by
      calc |DiplomPhysical.Pullback.HalfLineResponse.outwardV (Q1coefR P φm φp q q' (p₀ t))
            (HfamP P φm φp q q' E (p₀ t)) (dOneP P φm φp E) z t|
          ≤ |Q1R P φm φp q q' E (p₀ t) z t|
            + |DiplomPhysical.Pullback.HalfLineResponse.outwardV (Q1coefR P φm φp q q' (p₀ t))
                (HfamP P φm φp q q' E (p₀ t)) (dOneP P φm φp E) z t| :=
            le_add_of_nonneg_left (abs_nonneg _)
        _ ≤ C' * Real.exp (-l * |z|) := h2
    rw [abs_of_nonneg hz] at h3 ⊢
    exact h3
  have hQ1 : ∀ z, 0 ≤ z → HasDerivWithinAt (fun z => Q1R P φm φp q q' E (p₀ t) z t)
      (DiplomPhysical.Pullback.HalfLineResponse.outwardV (Q1coefR P φm φp q q' (p₀ t))
        (HfamP P φm φp q q' E (p₀ t)) (dOneP P φm φp E) z t) (Ici 0) z :=
    fun z hz => (hjet t z hz).1
  have hV1 : ∀ z, 0 ≤ z → HasDerivWithinAt (fun z =>
      DiplomPhysical.Pullback.HalfLineResponse.outwardV (Q1coefR P φm φp q q' (p₀ t))
        (HfamP P φm φp q q' E (p₀ t)) (dOneP P φm φp E) z t)
      (DiplomPhysical.Pullback.FirstMatch.layerAx P.Ap (Icc P.stateLo P.stateHi) P.x0 φp Qp z t
          * Q1R P φm φp q q' E (p₀ t) z t
        + DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp z t
          * DiplomPhysical.Pullback.HalfLineResponse.outwardV (Q1coefR P φm φp q q' (p₀ t))
            (HfamP P φm φp q q' E (p₀ t)) (dOneP P φm φp E) z t
        + DiplomPhysical.Pullback.FirstMatch.Hp P E φp Qp z t) (Ici 0) z := by
    intro z hz
    have h2 := (hjet t z hz).2
    have hcoef : DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp
        (fun ξ s => Qcl P φm φp q q' .plus ξ s (p₀ t)) z t
        = DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp z t := by
      have hv := Qcl_plus_eq_Qp i hq hq' hgap hr hr0 qf (t := t) hz
      simp only [DiplomPhysical.Pullback.FirstMatch.layerA, hv]
    have hcoefX : DiplomPhysical.Pullback.FirstMatch.layerAx P.Ap (Icc P.stateLo P.stateHi)
        P.x0 φp (fun ξ s => Qcl P φm φp q q' .plus ξ s (p₀ t)) z t
        = DiplomPhysical.Pullback.FirstMatch.layerAx P.Ap (Icc P.stateLo P.stateHi)
            P.x0 φp Qp z t := by
      have hv := Qcl_plus_eq_Qp i hq hq' hgap hr hr0 qf (t := t) hz
      have hd := deriv_Qcl_plus_eq_Qp i hq hq' hgap hr hr0 qf (t := t) hz
      simp only [DiplomPhysical.Pullback.FirstMatch.layerAx, hv, hd]
    rw [hcoefX, hcoef, HfamP_p0 i hq hq' hgap hr hr0 qf hz] at h2
    exact h2
  have h0 : Q1R P φm φp q q' E (p₀ t) 0 t
      = -regular1 P φm φp E .plus (P.x0 t) t :=
    Q1R_value i hq hq' hgap (p₀ t) hC hk hbd t
  have hbr := Q1_bridge_of_solves_plus i qf t
    (Q1 := fun z => Q1R P φm φp q q' E (p₀ t) z t)
    (V1 := fun z => DiplomPhysical.Pullback.HalfLineResponse.outwardV
      (Q1coefR P φm φp q q' (p₀ t)) (HfamP P φm φp q q' E (p₀ t)) (dOneP P φm φp E) z t)
    hQ1 hV1 h0 lQ1 lV1
  intro z hz
  have h1 := hbr z hz
  linarith
end Rev128SecondOrderBarrier
