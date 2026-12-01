import SingularPerturbation.MathlibBridge

open Real
namespace DiplomExample
noncomputable def phiMinus (u : ℝ → ℝ) (x t : ℝ) : ℝ :=
  u t * Real.exp (-(x + 1) / 4)
noncomputable def phiPlus (u : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (u t - 4) * Real.exp ((x - 1) / 50) + 4
lemma phiMinus_solves_reduced (u : ℝ → ℝ) (x t : ℝ) :
    4 * deriv (fun y : ℝ => phiMinus u y t) x + phiMinus u x t = 0 := by
  have hinner : HasDerivAt (fun y : ℝ => -(y + 1) / 4) (-(1 / 4)) x := by
    have h1 : HasDerivAt (fun y : ℝ => y + 1) 1 x := (hasDerivAt_id x).add_const 1
    have h2 : HasDerivAt (fun y : ℝ => -(y + 1)) (-1) x := h1.neg
    simpa only [neg_div] using h2.div_const 4
  have hbase : HasDerivAt (fun y : ℝ => Real.exp (-(y + 1) / 4))
      (Real.exp (-(x + 1) / 4) * (-(1 / 4))) x := hinner.exp
  have hterm : HasDerivAt (fun y : ℝ => u t * Real.exp (-(y + 1) / 4))
      (u t * (Real.exp (-(x + 1) / 4) * (-(1 / 4)))) x :=
    hbase.const_mul (u t)
  rw [show (fun y : ℝ => phiMinus u y t) = fun y => u t * Real.exp (-(y + 1) / 4) from rfl]
  rw [hterm.deriv]
  unfold phiMinus
  ring
lemma phiMinus_boundary (u : ℝ → ℝ) (t : ℝ) : phiMinus u (-1) t = u t := by
  unfold phiMinus
  simp
lemma phiPlus_solves_reduced (u : ℝ → ℝ) (x t : ℝ) :
    -50 * deriv (fun y : ℝ => phiPlus u y t) x + (phiPlus u x t - 4) = 0 := by
  have hinner : HasDerivAt (fun y : ℝ => (y - 1) / 50) (1 / 50) x := by
    have h1 : HasDerivAt (fun y : ℝ => y - 1) 1 x := (hasDerivAt_id x).sub_const 1
    simpa using h1.div_const 50
  have hbase : HasDerivAt (fun y : ℝ => Real.exp ((y - 1) / 50))
      (Real.exp ((x - 1) / 50) * (1 / 50)) x := hinner.exp
  have hterm : HasDerivAt (fun y : ℝ => (u t - 4) * Real.exp ((y - 1) / 50))
      ((u t - 4) * (Real.exp ((x - 1) / 50) * (1 / 50))) x :=
    hbase.const_mul (u t - 4)
  have hwhole : HasDerivAt (fun y : ℝ => (u t - 4) * Real.exp ((y - 1) / 50) + 4)
      ((u t - 4) * (Real.exp ((x - 1) / 50) * (1 / 50))) x :=
    hterm.add_const 4
  rw [show (fun y : ℝ => phiPlus u y t) = fun y => (u t - 4) * Real.exp ((y - 1) / 50) + 4
      from rfl]
  rw [hwhole.deriv]
  unfold phiPlus
  ring
lemma phiPlus_boundary (u : ℝ → ℝ) (t : ℝ) : phiPlus u 1 t = u t := by
  unfold phiPlus
  simp
end DiplomExample
