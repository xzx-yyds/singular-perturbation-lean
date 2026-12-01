import SingularPerturbation.Rev127D4Slab

set_option autoImplicit false
open Set Filter
open scoped Topology intervalIntegral ContDiff
open DiplomPhysical
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularData

namespace Rev126ReviewPlanD4

noncomputable def foldPer (P : EquationData) (κ : ℝ) (x t : ℝ) : ℝ := |x - P.x0 t| + κ

noncomputable def thetaPer (P : EquationData) (m δ κ : ℝ) (w : Function2) : Function2 :=
  fun x t => (w x t - m) - δ * foldPer P κ x t

theorem foldPer_nonneg {P : EquationData} {κ x t : ℝ} (hκ : 0 ≤ κ) :
    0 ≤ foldPer P κ x t := by
  simp only [foldPer]
  have := abs_nonneg (x - P.x0 t)
  linarith

theorem abs_foldPer_le {P : EquationData} {κ x t : ℝ}
    (hx1 : -1 ≤ x) (hx2 : x ≤ 1)
    (hi1 : -1 < P.x0 t) (hi2 : P.x0 t < 1) (hκ : 0 ≤ κ) :
    |foldPer P κ x t| ≤ 2 + κ := by
  have h1 : |x - P.x0 t| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith
  have h2 : 0 ≤ |x - P.x0 t| + κ := by linarith [abs_nonneg (x - P.x0 t)]
  simp only [foldPer]
  rw [abs_of_nonneg h2]
  linarith

theorem foldPer_at_iface {P : EquationData} {κ t : ℝ} :
    foldPer P κ (P.x0 t) t = κ := by
  simp only [foldPer]
  rw [sub_self, abs_zero]; ring

theorem continuousOn_foldPer {P : EquationData} {κ : ℝ} (hx0 : Continuous P.x0) :
    Continuous (fun p : ℝ × ℝ => foldPer P κ p.1 p.2) := by
  simp only [foldPer]
  exact (((continuous_fst.sub (hx0.comp continuous_snd)).abs).add continuous_const)

theorem foldPer_dx_of_lt {P : EquationData} {κ x t : ℝ} (h : P.x0 t < x) :
    dx (fun x t => foldPer P κ x t) x t = 1 := by
  unfold dx
  have hρ : (0:ℝ) < x - P.x0 t := by linarith
  have heq : (fun y => foldPer P κ y t) =ᶠ[𝓝 x] (fun y => (y - P.x0 t) + κ) := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds x hρ) ?_
    intro y hy
    have h1 : |y - x| < x - P.x0 t := by simpa [Real.dist_eq] using hy
    have h2 : P.x0 t < y := by
      have := abs_lt.mp h1; linarith [this.1]
    simp only [foldPer]
    rw [abs_of_pos (by linarith : (0:ℝ) < y - P.x0 t)]
  rw [heq.deriv_eq]
  simp

theorem foldPer_dx_of_gt {P : EquationData} {κ x t : ℝ} (h : x < P.x0 t) :
    dx (fun x t => foldPer P κ x t) x t = -1 := by
  unfold dx
  have hρ : (0:ℝ) < P.x0 t - x := by linarith
  have heq : (fun y => foldPer P κ y t) =ᶠ[𝓝 x] (fun y => (P.x0 t - y) + κ) := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds x hρ) ?_
    intro y hy
    have h1 : |y - x| < P.x0 t - x := by simpa [Real.dist_eq] using hy
    have h2 : y < P.x0 t := by
      have := abs_lt.mp h1; linarith [this.2]
    simp only [foldPer]
    rw [abs_of_neg (by linarith : y - P.x0 t < 0)]; ring
  rw [heq.deriv_eq]
  simp

theorem foldPer_dxx_of_ne {P : EquationData} {κ x t : ℝ} (h : x ≠ P.x0 t) :
    dxx (fun x t => foldPer P κ x t) x t = 0 := by
  unfold dxx
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hρ : (0:ℝ) < P.x0 t - x := by linarith
    have heq : (fun y => dx (fun x t => foldPer P κ x t) y t) =ᶠ[𝓝 x] (fun _ => (-1:ℝ)) := by
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds x hρ) ?_
      intro y hy
      have h1 : |y - x| < P.x0 t - x := by simpa [Real.dist_eq] using hy
      exact foldPer_dx_of_gt (by have := abs_lt.mp h1; linarith [this.2])
    rw [heq.deriv_eq, deriv_const]
  · have hρ : (0:ℝ) < x - P.x0 t := by linarith
    have heq : (fun y => dx (fun x t => foldPer P κ x t) y t) =ᶠ[𝓝 x] (fun _ => (1:ℝ)) := by
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds x hρ) ?_
      intro y hy
      have h1 : |y - x| < x - P.x0 t := by simpa [Real.dist_eq] using hy
      exact foldPer_dx_of_lt (by have := abs_lt.mp h1; linarith [this.1])
    rw [heq.deriv_eq, deriv_const]

theorem foldPer_hasDerivAt_x {P : EquationData} {κ y t : ℝ} (h : y ≠ P.x0 t) :
    HasDerivAt (fun z => foldPer P κ z t) (dx (fun x t => foldPer P κ x t) y t) y := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [foldPer_dx_of_gt hlt]

    have hρ : (0:ℝ) < P.x0 t - y := by linarith
    have heq : (fun z => foldPer P κ z t) =ᶠ[𝓝 y] (fun z => (P.x0 t - z) + κ) := by
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds y hρ) ?_
      intro z hz
      have h1 : |z - y| < P.x0 t - y := by simpa [Real.dist_eq] using hz
      have h2 : z < P.x0 t := by have := abs_lt.mp h1; linarith [this.2]
      simp only [foldPer]
      rw [abs_of_neg (by linarith : z - P.x0 t < 0)]; ring
    have hbase : HasDerivAt (fun z : ℝ => (P.x0 t - z) + κ) (-1) y := by
      have h1 : HasDerivAt (fun z : ℝ => P.x0 t - z) (-1) y := by
        simpa using (hasDerivAt_id y).const_sub (P.x0 t)
      simpa using h1.const_add κ
    exact hbase.congr_of_eventuallyEq heq
  · rw [foldPer_dx_of_lt hgt]
    have hρ : (0:ℝ) < y - P.x0 t := by linarith
    have heq : (fun z => foldPer P κ z t) =ᶠ[𝓝 y] (fun z => (z - P.x0 t) + κ) := by
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds y hρ) ?_
      intro z hz
      have h1 : |z - y| < y - P.x0 t := by simpa [Real.dist_eq] using hz
      have h2 : P.x0 t < z := by have := abs_lt.mp h1; linarith [this.1]
      simp only [foldPer]
      rw [abs_of_pos (by linarith : (0:ℝ) < z - P.x0 t)]
    have hbase : HasDerivAt (fun z : ℝ => (z - P.x0 t) + κ) (1:ℝ) y := by
      have h1 : HasDerivAt (fun z : ℝ => z - P.x0 t) (1:ℝ) y := (hasDerivAt_id y).sub_const _
      simpa using h1.const_add κ
    exact hbase.congr_of_eventuallyEq heq

theorem foldPer_dt_of_ne {P : EquationData} {κ x t : ℝ}
    (hx0c : ContinuousAt P.x0 t) (hx0d : HasDerivAt P.x0 (deriv P.x0 t) t)
    (h : x ≠ P.x0 t) :
    HasDerivAt (fun s => foldPer P κ x s) (dt (fun x t => foldPer P κ x t) x t) t := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hev : (fun s => foldPer P κ x s) =ᶠ[𝓝 t] (fun s => (P.x0 s - x) + κ) := by
      filter_upwards [hx0c.preimage_mem_nhds (Ioi_mem_nhds hlt)] with s hs
      have hs' : P.x0 s ∈ Ioi x := hs
      simp only [foldPer]
      rw [abs_of_neg (by linarith [mem_Ioi.mp hs'] : x - P.x0 s < 0)]
      ring
    have hbase : HasDerivAt (fun s : ℝ => (P.x0 s - x) + κ) (deriv P.x0 t) t := by
      simpa using (hx0d.sub_const x).const_add κ
    have hval : dt (fun x t => foldPer P κ x t) x t = deriv P.x0 t := by
      unfold dt
      exact (hbase.congr_of_eventuallyEq hev).deriv
    rw [hval]
    exact hbase.congr_of_eventuallyEq hev
  · have hev : (fun s => foldPer P κ x s) =ᶠ[𝓝 t] (fun s => (x - P.x0 s) + κ) := by
      filter_upwards [hx0c.preimage_mem_nhds (Iio_mem_nhds hgt)] with s hs
      have hs' : P.x0 s ∈ Iio x := hs
      simp only [foldPer]
      rw [abs_of_pos (by linarith [mem_Iio.mp hs'] : (0:ℝ) < x - P.x0 s)]
    have hbase : HasDerivAt (fun s : ℝ => (x - P.x0 s) + κ) (-deriv P.x0 t) t := by
      have h1 : HasDerivAt (fun s : ℝ => x - P.x0 s) (-deriv P.x0 t) t := by
        simpa using hx0d.const_sub x
      simpa using h1.const_add κ
    have hval : dt (fun x t => foldPer P κ x t) x t = -deriv P.x0 t := by
      unfold dt
      exact (hbase.congr_of_eventuallyEq hev).deriv
    rw [hval]
    exact hbase.congr_of_eventuallyEq hev

theorem foldPer_dt_of_lt {P : EquationData} {κ x t : ℝ}
    (hx0c : ContinuousAt P.x0 t) (hx0d : HasDerivAt P.x0 (deriv P.x0 t) t)
    (h : x < P.x0 t) :
    dt (fun x t => foldPer P κ x t) x t = deriv P.x0 t := by
  have hev : (fun s => foldPer P κ x s) =ᶠ[𝓝 t] (fun s => (P.x0 s - x) + κ) := by
    filter_upwards [hx0c.preimage_mem_nhds (Ioi_mem_nhds h)] with s hs
    have hs' : P.x0 s ∈ Ioi x := hs
    simp only [foldPer]
    rw [abs_of_neg (by linarith [mem_Ioi.mp hs'] : x - P.x0 s < 0)]
    ring
  have hbase : HasDerivAt (fun s : ℝ => (P.x0 s - x) + κ) (deriv P.x0 t) t := by
    simpa using (hx0d.sub_const x).const_add κ
  unfold dt
  exact (hbase.congr_of_eventuallyEq hev).deriv

theorem foldPer_dt_of_gt {P : EquationData} {κ x t : ℝ}
    (hx0c : ContinuousAt P.x0 t) (hx0d : HasDerivAt P.x0 (deriv P.x0 t) t)
    (h : P.x0 t < x) :
    dt (fun x t => foldPer P κ x t) x t = -deriv P.x0 t := by
  have hev : (fun s => foldPer P κ x s) =ᶠ[𝓝 t] (fun s => (x - P.x0 s) + κ) := by
    filter_upwards [hx0c.preimage_mem_nhds (Iio_mem_nhds h)] with s hs
    have hs' : P.x0 s ∈ Iio x := hs
    simp only [foldPer]
    rw [abs_of_pos (by linarith [mem_Iio.mp hs'] : (0:ℝ) < x - P.x0 s)]
  have hbase : HasDerivAt (fun s : ℝ => (x - P.x0 s) + κ) (-deriv P.x0 t) t := by
    have h1 : HasDerivAt (fun s : ℝ => x - P.x0 s) (-deriv P.x0 t) t := by
      simpa using hx0d.const_sub x
    simpa using h1.const_add κ
  unfold dt
  exact (hbase.congr_of_eventuallyEq hev).deriv

theorem foldPer_hasDerivWithinAt_Ioi (P : EquationData) (κ t : ℝ) :
    HasDerivWithinAt (fun x => foldPer P κ x t) 1 (Ioi (P.x0 t)) (P.x0 t) := by
  have hbase : HasDerivWithinAt (fun z : ℝ => (z - P.x0 t) + κ) (1:ℝ)
      (Ioi (P.x0 t)) (P.x0 t) := by
    have h1 : HasDerivAt (fun z : ℝ => (z - P.x0 t) + κ) (1:ℝ) (P.x0 t) := by
      have h2 : HasDerivAt (fun z : ℝ => z - P.x0 t) (1:ℝ) (P.x0 t) :=
        (hasDerivAt_id _).sub_const _
      simpa using h2.const_add κ
    exact h1.hasDerivWithinAt
  refine hbase.congr (fun z hz => ?_) ?_
  · simp only [foldPer]
    rw [abs_of_pos (by linarith [mem_Ioi.mp hz] : (0:ℝ) < z - P.x0 t)]
  · simp only [foldPer]
    rw [sub_self, abs_zero]

theorem foldPer_hasDerivWithinAt_Iio (P : EquationData) (κ t : ℝ) :
    HasDerivWithinAt (fun x => foldPer P κ x t) (-1) (Iio (P.x0 t)) (P.x0 t) := by
  have hbase : HasDerivWithinAt (fun z : ℝ => (P.x0 t - z) + κ) (-1:ℝ)
      (Iio (P.x0 t)) (P.x0 t) := by
    have h1 : HasDerivAt (fun z : ℝ => (P.x0 t - z) + κ) (-1:ℝ) (P.x0 t) := by
      have h2 : HasDerivAt (fun z : ℝ => P.x0 t - z) (-1:ℝ) (P.x0 t) := by
        simpa using (hasDerivAt_id (P.x0 t)).const_sub (P.x0 t)
      simpa using h2.const_add κ
    exact h1.hasDerivWithinAt
  refine hbase.congr (fun z hz => ?_) ?_
  · simp only [foldPer]
    rw [abs_of_neg (by linarith [mem_Iio.mp hz] : z - P.x0 t < 0)]
    ring
  · simp only [foldPer]
    rw [sub_self, abs_zero]

theorem interfaceJump_foldPer (P : EquationData) (κ t : ℝ) :
    interfaceJump P (fun x t => foldPer P κ x t) t = 2 := by
  have h1 : derivWithin (fun x => foldPer P κ x t) (Ioi (P.x0 t)) (P.x0 t) = 1 :=
    (foldPer_hasDerivWithinAt_Ioi P κ t).derivWithin (uniqueDiffWithinAt_Ioi _)
  have h2 : derivWithin (fun x => foldPer P κ x t) (Iio (P.x0 t)) (P.x0 t) = -1 :=
    (foldPer_hasDerivWithinAt_Iio P κ t).derivWithin (uniqueDiffWithinAt_Iio _)
  unfold interfaceJump
  rw [h1, h2]; ring

theorem thetaPer_dx {P : EquationData} {m δ κ : ℝ} {w : Function2} {y t : ℝ}
    (hne : y ≠ P.x0 t)
    (hw : HasDerivAt (fun z => w z t) (dx w y t) y) :
    dx (thetaPer P m δ κ w) y t
      = dx w y t - δ * dx (fun x t => foldPer P κ x t) y t := by
  have hcomb : HasDerivAt (fun z => thetaPer P m δ κ w z t)
      (dx w y t - δ * dx (fun x t => foldPer P κ x t) y t) y :=
    (hw.sub_const m).sub
      ((foldPer_hasDerivAt_x (P := P) (κ := κ) hne).const_mul δ)
  exact hcomb.deriv

theorem thetaPer_dxx {P : EquationData} {m δ κ : ℝ} {w : Function2} {y t : ℝ}
    (hne : y ≠ P.x0 t)
    (hwnear : ∀ᶠ z in 𝓝 y, HasDerivAt (fun z' => w z' t) (dx w z t) z)
    (hw2 : HasDerivAt (fun z => dx w z t) (dxx w y t) y) :
    dxx (thetaPer P m δ κ w) y t = dxx w y t := by
  have hev : (fun z => dx (thetaPer P m δ κ w) z t)
      =ᶠ[𝓝 y] (fun z => dx w z t - δ * dx (fun x t => foldPer P κ x t) z t) := by
    filter_upwards [hwnear, isOpen_compl_singleton.mem_nhds
      (show y ∈ ({P.x0 t} : Set ℝ)ᶜ from hne)] with z hz hzne
    exact thetaPer_dx hzne hz
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hconst : (fun z => dx (fun x t => foldPer P κ x t) z t) =ᶠ[𝓝 y] (fun _ => (-1:ℝ)) := by
      filter_upwards [Iio_mem_nhds hlt] with z hz
      exact foldPer_dx_of_gt hz
    have hev2 : (fun z => dx (thetaPer P m δ κ w) z t) =ᶠ[𝓝 y]
        (fun z => dx w z t - δ * (-1)) := by
      filter_upwards [hev, hconst] with z h1 h2
      rw [h1, h2]
    have hD : HasDerivAt (fun z => dx w z t - δ * (-1)) (dxx w y t) y :=
      hw2.sub_const (δ * (-1))
    rw [show dxx (thetaPer P m δ κ w) y t
        = deriv (fun z => dx (thetaPer P m δ κ w) z t) y from rfl, hev2.deriv_eq, hD.deriv]
  · have hconst : (fun z => dx (fun x t => foldPer P κ x t) z t) =ᶠ[𝓝 y] (fun _ => (1:ℝ)) := by
      filter_upwards [Ioi_mem_nhds hgt] with z hz
      exact foldPer_dx_of_lt hz
    have hev2 : (fun z => dx (thetaPer P m δ κ w) z t) =ᶠ[𝓝 y]
        (fun z => dx w z t - δ * 1) := by
      filter_upwards [hev, hconst] with z h1 h2
      rw [h1, h2]
    have hD : HasDerivAt (fun z => dx w z t - δ * 1) (dxx w y t) y :=
      hw2.sub_const (δ * 1)
    rw [show dxx (thetaPer P m δ κ w) y t
        = deriv (fun z => dx (thetaPer P m δ κ w) z t) y from rfl, hev2.deriv_eq, hD.deriv]

theorem thetaPer_hasDerivAt_dxx {P : EquationData} {m δ κ : ℝ} {w : Function2} {y t : ℝ}
    (hne : y ≠ P.x0 t)
    (hwnear : ∀ᶠ z in 𝓝 y, HasDerivAt (fun z' => w z' t) (dx w z t) z)
    (hw2 : HasDerivAt (fun z => dx w z t) (dxx w y t) y) :
    HasDerivAt (fun z => dx (thetaPer P m δ κ w) z t)
      (dxx (thetaPer P m δ κ w) y t) y := by
  have hd : dxx (thetaPer P m δ κ w) y t = dxx w y t :=
    thetaPer_dxx (κ := κ) hne hwnear hw2
  rw [hd]
  have hev : (fun z => dx (thetaPer P m δ κ w) z t)
      =ᶠ[𝓝 y] (fun z => dx w z t - δ * dx (fun x t => foldPer P κ x t) z t) := by
    filter_upwards [hwnear, isOpen_compl_singleton.mem_nhds
      (show y ∈ ({P.x0 t} : Set ℝ)ᶜ from hne)] with z hz hzne
    exact thetaPer_dx hzne hz
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hconst : (fun z => dx (fun x t => foldPer P κ x t) z t) =ᶠ[𝓝 y] (fun _ => (-1:ℝ)) := by
      filter_upwards [Iio_mem_nhds hlt] with z hz
      exact foldPer_dx_of_gt hz
    have hev2 : (fun z => dx (thetaPer P m δ κ w) z t) =ᶠ[𝓝 y]
        (fun z => dx w z t - δ * (-1)) := by
      filter_upwards [hev, hconst] with z h1 h2
      rw [h1, h2]
    exact (hw2.sub_const (δ * (-1))).congr_of_eventuallyEq hev2
  · have hconst : (fun z => dx (fun x t => foldPer P κ x t) z t) =ᶠ[𝓝 y] (fun _ => (1:ℝ)) := by
      filter_upwards [Ioi_mem_nhds hgt] with z hz
      exact foldPer_dx_of_lt hz
    have hev2 : (fun z => dx (thetaPer P m δ κ w) z t) =ᶠ[𝓝 y]
        (fun z => dx w z t - δ * 1) := by
      filter_upwards [hev, hconst] with z h1 h2
      rw [h1, h2]
    exact (hw2.sub_const (δ * 1)).congr_of_eventuallyEq hev2

theorem thetaPer_dt_val {P : EquationData} {m δ κ : ℝ} {w : Function2} {x t : ℝ}
    (hw : HasDerivAt (fun s => w x s) (dt w x t) t)
    (hφ : HasDerivAt (fun s => foldPer P κ x s) (dt (fun x t => foldPer P κ x t) x t) t) :
    dt (thetaPer P m δ κ w) x t
      = dt w x t - δ * dt (fun x t => foldPer P κ x t) x t := by
  have hcomb : HasDerivAt (fun s => thetaPer P m δ κ w x s)
      (dt w x t - δ * dt (fun x t => foldPer P κ x t) x t) t :=
    (hw.sub_const m).sub (hφ.const_mul δ)
  exact hcomb.deriv

theorem thetaPer_hasDerivAt_dt {P : EquationData} {m δ κ : ℝ} {w : Function2} {x t : ℝ}
    (hw : HasDerivAt (fun s => w x s) (dt w x t) t)
    (hφ : HasDerivAt (fun s => foldPer P κ x s) (dt (fun x t => foldPer P κ x t) x t) t) :
    HasDerivAt (fun s => thetaPer P m δ κ w x s) (dt (thetaPer P m δ κ w) x t) t := by
  have hd : dt (thetaPer P m δ κ w) x t
      = dt w x t - δ * dt (fun x t => foldPer P κ x t) x t :=
    thetaPer_dt_val (P := P) hw hφ
  rw [hd]
  exact (hw.sub_const m).sub (hφ.const_mul δ)

theorem linearOp_thetaPer_eq {P : EquationData} {m δ κ ε : ℝ} {b c w : Function2}
    {q : ℝ × ℝ}
    (hdx : dx (thetaPer P m δ κ w) q.1 q.2
      = dx w q.1 q.2 - δ * dx (fun x t => foldPer P κ x t) q.1 q.2)
    (hdxx : dxx (thetaPer P m δ κ w) q.1 q.2 = dxx w q.1 q.2)
    (hdxx0 : dxx (fun x t => foldPer P κ x t) q.1 q.2 = 0)
    (hdt : dt (thetaPer P m δ κ w) q.1 q.2
      = dt w q.1 q.2 - δ * dt (fun x t => foldPer P κ x t) q.1 q.2) :
    linearOp ε b c (thetaPer P m δ κ w) q.1 q.2
      = linearOp ε b c w q.1 q.2 + c q.1 q.2 * m
        - δ * linearOp ε b c (fun x t => foldPer P κ x t) q.1 q.2 := by
  simp only [linearOp] at *
  rw [hdx, hdxx, hdxx0, hdt]
  have hv : thetaPer P m δ κ w q.1 q.2
      = (w q.1 q.2 - m) - δ * foldPer P κ q.1 q.2 := rfl
  rw [hv]
  ring

theorem linearOp_thetaPer_leb {P : EquationData} {ε γ N M K κ δ m : ℝ}
    {b c w : Function2} {q : ℝ × ℝ}
    (hm : m < 0) (hδ : 0 < δ)
    (hcl : γ ≤ c q.1 q.2)
    (hLw : linearOp ε b c w q.1 q.2 ≤ 0)
    (hLφ : -(ε * (1 + K) + M + N * (2 + κ)) ≤
      linearOp ε b c (fun x t => foldPer P κ x t) q.1 q.2)
    (hδM : δ * (ε * (1 + K) + M + N * (2 + κ)) ≤ γ * (-m))
    (hid : linearOp ε b c (thetaPer P m δ κ w) q.1 q.2
      = linearOp ε b c w q.1 q.2 + c q.1 q.2 * m
        - δ * linearOp ε b c (fun x t => foldPer P κ x t) q.1 q.2) :
    linearOp ε b c (thetaPer P m δ κ w) q.1 q.2 ≤ 0 := by
  rw [hid]
  have hcm : c q.1 q.2 * m ≤ γ * m := by nlinarith
  have hδφ : -δ * linearOp ε b c (fun x t => foldPer P κ x t) q.1 q.2
      ≤ δ * (ε * (1 + K) + M + N * (2 + κ)) := by nlinarith
  nlinarith

theorem linearOp_foldPer_ge {P : EquationData} {κ ε K M N : ℝ} {b c : Function2}
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hε : 0 < ε)
    {q : ℝ × ℝ} (hside : q.1 < P.x0 q.2 ∨ P.x0 q.2 < q.1)
    (hx0c : ContinuousAt P.x0 q.2) (hxd : HasDerivAt P.x0 (deriv P.x0 q.2) q.2)
    (hb : |b q.1 q.2| ≤ M) (hc : c q.1 q.2 ≤ N) (hKx : |deriv P.x0 q.2| ≤ K)
    (hx1 : -1 ≤ q.1) (hx2 : q.1 ≤ 1) (hi1 : -1 < P.x0 q.2) (hi2 : P.x0 q.2 < 1)
    (hκ : 0 ≤ κ) :
    -(ε * (1 + K) + M + N * (2 + κ)) ≤
      linearOp ε b c (fun x t => foldPer P κ x t) q.1 q.2 := by
  have hφnn : 0 ≤ foldPer P κ q.1 q.2 := foldPer_nonneg hκ
  have hφ : foldPer P κ q.1 q.2 ≤ 2 + κ :=
    (abs_le.mp (abs_foldPer_le hx1 hx2 hi1 hi2 hκ)).2
  have hdxv : |dx (fun x t => foldPer P κ x t) q.1 q.2| ≤ 1 := by
    rcases hside with hlt | hgt
    · rw [foldPer_dx_of_gt hlt]; norm_num
    · rw [foldPer_dx_of_lt hgt]; norm_num
  have hdtv : |dt (fun x t => foldPer P κ x t) q.1 q.2| ≤ K := by
    rcases hside with hlt | hgt
    · rw [foldPer_dt_of_lt hx0c hxd hlt]; exact hKx
    · rw [foldPer_dt_of_gt hx0c hxd hgt, abs_neg]; exact hKx
  have hdxx0 : dxx (fun x t => foldPer P κ x t) q.1 q.2 = 0 := by
    rcases hside with hlt | hgt
    · exact foldPer_dxx_of_ne (ne_of_lt hlt)
    · exact foldPer_dxx_of_ne (ne_of_gt hgt)
  have hcφ : c q.1 q.2 * foldPer P κ q.1 q.2 ≤ N * (2 + κ) := by
    have h1 : c q.1 q.2 * foldPer P κ q.1 q.2 ≤ N * foldPer P κ q.1 q.2 :=
      mul_le_mul_of_nonneg_right hc hφnn
    nlinarith [mul_le_mul_of_nonneg_left hφ hN]
  have hbdx : |b q.1 q.2 * dx (fun x t => foldPer P κ x t) q.1 q.2| ≤ M := by
    rw [abs_mul]
    calc |b q.1 q.2| * |dx (fun x t => foldPer P κ x t) q.1 q.2| ≤ M * 1 :=
          mul_le_mul hb hdxv (abs_nonneg _) hM
      _ = M := by ring
  have hbdx' := abs_le.mp hbdx
  have hεdt : |ε * dt (fun x t => foldPer P κ x t) q.1 q.2| ≤ ε * K := by
    rw [abs_mul, abs_of_pos hε]
    exact mul_le_mul le_rfl hdtv (abs_nonneg _) hε.le
  have hεdt' := abs_le.mp hεdt
  simp only [linearOp, hdxx0]
  nlinarith [hεdt'.1, hεdt'.2, hbdx'.1, hbdx'.2, hcφ]

theorem foldPer_periodic {P : EquationData} {κ : ℝ} (hper : ∀ t, P.x0 (t + P.T) = P.x0 t)
    (x t : ℝ) : foldPer P κ x (t + P.T) = foldPer P κ x t := by
  simp only [foldPer, hper]

theorem thetaPer_periodic {P : EquationData} {m δ κ : ℝ} {w : Function2}
    (hper : ∀ t, P.x0 (t + P.T) = P.x0 t)
    (hwper : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ t, w x (t + P.T) = w x t)
    {x t : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    thetaPer P m δ κ w x (t + P.T) = thetaPer P m δ κ w x t := by
  simp only [thetaPer, hwper x hx t, foldPer_periodic hper]

theorem periodic_min_principle {P : EquationData} {ε γ N M K κ : ℝ} {b c w : Function2}
    (hε : 0 < ε) (hγ : 0 < γ) (hγN : γ ≤ N) (hM : 0 ≤ M) (hκ : 0 < κ) (hKnn : 0 ≤ K)
    (hT : 0 < P.T) (hx0per : ∀ t, P.x0 (t + P.T) = P.x0 t)
    (hx0c : Continuous P.x0) (hx0d : ∀ t, HasDerivAt P.x0 (deriv P.x0 t) t)
    (hx0K : ∀ t, |deriv P.x0 t| ≤ K)
    (hinside : ∀ t, P.x0 t ∈ Ioo (-1 : ℝ) 1)
    (hbL : ∀ q ∈ leftOpen P.x0, |b q.1 q.2| ≤ M ∧ γ ≤ c q.1 q.2 ∧ c q.1 q.2 ≤ N)
    (hbR : ∀ q ∈ rightOpen P.x0, |b q.1 q.2| ≤ M ∧ γ ≤ c q.1 q.2 ∧ c q.1 q.2 ≤ N)
    (hcls : PeriodicClass P w)
    (hbdy : ∀ t, 0 ≤ w (-1) t ∧ 0 ≤ w 1 t)
    (hjump : NegativeJumpOn P w univ)
    (heqL : ∀ q ∈ leftOpen P.x0, w q.1 q.2 < 0 → linearOp ε b c w q.1 q.2 ≤ 0)
    (heqR : ∀ q ∈ rightOpen P.x0, w q.1 q.2 < 0 → linearOp ε b c w q.1 q.2 ≤ 0) :
    ∀ p ∈ closedStrip, 0 ≤ w p.1 p.2 := by
  intro p hp
  have hpI : p.1 ∈ Icc (-1 : ℝ) 1 := hp.1
  by_contra hcon
  have hpneg : w p.1 p.2 < 0 := not_le.mp hcon
  set t₀ : ℝ := p.2 with ht₀def
  set S₁ : ℝ := t₀ + P.T with hS₁def
  have ht₀S : t₀ ≤ S₁ := by rw [hS₁def]; linarith
  set W : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc t₀ S₁ with hWdef
  have hWcompact : IsCompact W := by rw [hWdef]; exact isCompact_Icc.prod isCompact_Icc
  have hWne : W.Nonempty := ⟨(0, t₀), by
    rw [hWdef]; exact ⟨⟨by norm_num, by norm_num⟩, ⟨le_rfl, ht₀S⟩⟩⟩
  have hWsub : W ⊆ closedStrip := by
    intro q hq
    rw [hWdef] at hq
    exact ⟨hq.1, trivial⟩
  have hWcont : ContinuousOn (Function.uncurry w) W := hcls.continuous.mono hWsub
  obtain ⟨r, hrW, hminr⟩ := hWcompact.exists_isMinOn hWne hWcont
  have hpW : p ∈ W := by
    rw [hWdef]; exact ⟨hpI, ⟨le_rfl, ht₀S⟩⟩
  set m : ℝ := w r.1 r.2 with hmdef
  have hmlt : m < 0 := by
    have h1 : w r.1 r.2 ≤ w p.1 p.2 := hminr hpW
    rw [hmdef]; linarith
  have hNnn : 0 ≤ N := le_trans hγ.le hγN
  set N₁ : ℝ := ε * (1 + K) + M + N * (2 + κ) with hN₁def
  have hN₁pos : 0 < N₁ := by
    have h1 : 0 < ε * (1 + K) := by nlinarith
    rw [hN₁def]; nlinarith
  set δ : ℝ := min ((-m) / (2 * (2 + κ))) (γ * (-m) / N₁) with hδdef
  have hδpos : 0 < δ := by
    rw [hδdef]
    apply lt_min
    · have h1 : (0:ℝ) < -m := by linarith
      have h2 : (0:ℝ) < 2 * (2 + κ) := by nlinarith
      exact div_pos h1 h2
    · have h1 : (0:ℝ) < -m := by linarith
      exact div_pos (mul_pos hγ h1) hN₁pos
  have hδ1 : δ * (2 + κ) ≤ -m := by
    have hle : δ ≤ (-m) / (2 * (2 + κ)) := by rw [hδdef]; exact min_le_left _ _
    have h2 : (0:ℝ) < 2 * (2 + κ) := by nlinarith
    have hstep : δ * (2 + κ) ≤ ((-m) / (2 * (2 + κ))) * (2 + κ) :=
      mul_le_mul_of_nonneg_right hle (by nlinarith)
    have heq : ((-m) / (2 * (2 + κ))) * (2 + κ) = (-m) / 2 := by
      rw [div_mul_eq_mul_div]; field_simp
    rw [heq] at hstep; linarith
  have hδ2 : δ * N₁ ≤ γ * (-m) := by
    have hle : δ ≤ γ * (-m) / N₁ := by rw [hδdef]; exact min_le_right _ _
    have h := mul_le_mul_of_nonneg_right hle hN₁pos.le
    rwa [div_mul_cancel₀ _ hN₁pos.ne'] at h
  have hN₁eq : N₁ = ε * (1 + K) + M + N * (2 + κ) := hN₁def

  have hwneg_of_neg : ∀ q ∈ closedStrip, thetaPer P m δ κ w q.1 q.2 < 0 → w q.1 q.2 < 0 := by
    intro q hq hΘneg
    have hφ : foldPer P κ q.1 q.2 ≤ 2 + κ :=
      (abs_le.mp (abs_foldPer_le hq.1.1 hq.1.2 (hinside q.2).1 (hinside q.2).2 hκ.le)).2
    have hv : thetaPer P m δ κ w q.1 q.2 = (w q.1 q.2 - m) - δ * foldPer P κ q.1 q.2 := rfl
    have hδφ : δ * foldPer P κ q.1 q.2 ≤ -m :=
      le_trans (mul_le_mul_of_nonneg_left hφ hδpos.le) hδ1
    rw [hv] at hΘneg
    linarith

  have hkey : ∀ q ∈ W, 0 ≤ thetaPer P m δ κ w q.1 q.2 := by
    intro q hqW
    by_contra hqn
    have hqneg : thetaPer P m δ κ w q.1 q.2 < 0 := not_le.mp hqn
    have hΘcont : ContinuousOn (fun z : ℝ × ℝ => thetaPer P m δ κ w z.1 z.2) W := by
      have h1 : ContinuousOn (fun z : ℝ × ℝ => w z.1 z.2 - m) W :=
        hWcont.sub continuousOn_const
      have h2 : ContinuousOn (fun z : ℝ × ℝ => δ * foldPer P κ z.1 z.2) W :=
        ((continuousOn_foldPer hx0c).continuousOn.mono hWsub).const_mul δ
      exact h1.sub h2
    obtain ⟨s, hsW, hminS⟩ := hWcompact.exists_isMinOn hWne hΘcont
    have hminS_all : ∀ q : ℝ × ℝ, q ∈ W →
        thetaPer P m δ κ w s.1 s.2 ≤ thetaPer P m δ κ w q.1 q.2 := by
      intro q hq'
      exact hminS hq'
    have hsneg : thetaPer P m δ κ w s.1 s.2 < 0 := lt_of_le_of_lt (hminS hqW) hqneg
    have hs1 : -1 ≤ s.1 := hsW.1.1
    have hs2 : s.1 ≤ 1 := hsW.1.2
    have hsτ : t₀ ≤ s.2 := hsW.2.1
    have hsS : s.2 ≤ S₁ := hsW.2.2
    have hsStrip : s ∈ closedStrip := hWsub hsW
    have hwsneg : w s.1 s.2 < 0 := hwneg_of_neg s hsStrip hsneg
    by_cases hxb : s.1 = -1 ∨ s.1 = 1
    ·
      have hws : 0 ≤ w s.1 s.2 := by
        rcases hxb with h | h
        · rw [h]; exact (hbdy s.2).1
        · rw [h]; exact (hbdy s.2).2
      have hφle : foldPer P κ s.1 s.2 ≤ 2 + κ :=
        (abs_le.mp (abs_foldPer_le hs1 hs2 (hinside s.2).1 (hinside s.2).2 hκ.le)).2
      have hv : thetaPer P m δ κ w s.1 s.2
          = (w s.1 s.2 - m) - δ * foldPer P κ s.1 s.2 := rfl
      have hδφ : δ * foldPer P κ s.1 s.2 ≤ -m :=
        le_trans (mul_le_mul_of_nonneg_left hφle hδpos.le) hδ1
      rw [hv] at hsneg
      linarith
    · have hsx1 : -1 < s.1 := lt_of_le_of_ne hs1 (by intro h; exact hxb (Or.inl h.symm))
      have hsx2 : s.1 < 1 := lt_of_le_of_ne hs2 (by intro h; exact hxb (Or.inr h))
      by_cases hiface : s.1 = P.x0 s.2
      ·
        have hminΘ : IsMinOn (Function.uncurry (thetaPer P m δ κ w)) W (P.x0 s.2, s.2) := by
          have he : (P.x0 s.2, s.2) = s := by rw [← hiface]
          rw [he]; exact hminS
        have hwneg : w (P.x0 s.2) s.2 < 0 := by
          have h := hwsneg
          rwa [hiface] at h
        have hjs : interfaceJump P w s.2 ≤ 0 := hjump s.2 (mem_univ _) hwneg

        have hL := hcls.traces.left s.2
        have hR := hcls.traces.right s.2
        have hLval : HasDerivWithinAt (fun z => thetaPer P m δ κ w z s.2)
            (derivWithin (fun z => w z s.2) (Iio (P.x0 s.2)) (P.x0 s.2) - δ * (-1))
            (Iio (P.x0 s.2)) (P.x0 s.2) :=
          (hL.sub_const m).sub ((foldPer_hasDerivWithinAt_Iio P κ s.2).const_mul δ)
        have hRval : HasDerivWithinAt (fun z => thetaPer P m δ κ w z s.2)
            (derivWithin (fun z => w z s.2) (Ioi (P.x0 s.2)) (P.x0 s.2) - δ * 1)
            (Ioi (P.x0 s.2)) (P.x0 s.2) :=
          (hR.sub_const m).sub ((foldPer_hasDerivWithinAt_Ioi P κ s.2).const_mul δ)
        have hρ1 : (0:ℝ) < P.x0 s.2 + 1 := by linarith [(hinside s.2).1]
        have hρ2 : (0:ℝ) < 1 - P.x0 s.2 := by linarith [(hinside s.2).2]
        have hminL : ∀ y, P.x0 s.2 - (P.x0 s.2 + 1) < y → y < P.x0 s.2 →
            thetaPer P m δ κ w (P.x0 s.2) s.2 ≤ thetaPer P m δ κ w y s.2 := by
          intro y hy1 hy2
          have hy : y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
          have h := hminS_all (y, s.2) ⟨hy, ⟨hsτ, hsS⟩⟩
          rwa [hiface] at h
        have hminR : ∀ y, P.x0 s.2 < y → y < P.x0 s.2 + (1 - P.x0 s.2) →
            thetaPer P m δ κ w (P.x0 s.2) s.2 ≤ thetaPer P m δ κ w y s.2 := by
          intro y hy1 hy2
          have hy : y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
          have h := hminS_all (y, s.2) ⟨hy, ⟨hsτ, hsS⟩⟩
          rwa [hiface] at h
        have hdL := derivWithin_Iio_nonpos_of_le hρ1 hLval hminL
        have hdR := derivWithin_Ioi_nonneg_of_le hρ2 hRval hminR
        have hjΘ : 0 ≤ interfaceJump P (fun x t => thetaPer P m δ κ w x t) s.2 := by
          unfold interfaceJump
          have h1 : derivWithin (fun x => thetaPer P m δ κ w x s.2) (Iio (P.x0 s.2)) (P.x0 s.2)
              = derivWithin (fun z => w z s.2) (Iio (P.x0 s.2)) (P.x0 s.2) - δ * (-1) :=
            (hLval.derivWithin (uniqueDiffWithinAt_Iio _))
          have h2 : derivWithin (fun x => thetaPer P m δ κ w x s.2) (Ioi (P.x0 s.2)) (P.x0 s.2)
              = derivWithin (fun z => w z s.2) (Ioi (P.x0 s.2)) (P.x0 s.2) - δ * 1 :=
            (hRval.derivWithin (uniqueDiffWithinAt_Ioi _))
          rw [h1, h2]; linarith
        have hjΘ' : interfaceJump P (fun x t => thetaPer P m δ κ w x t) s.2
            = interfaceJump P w s.2 - 2 * δ := by
          unfold interfaceJump
          have h1 : derivWithin (fun x => thetaPer P m δ κ w x s.2) (Iio (P.x0 s.2)) (P.x0 s.2)
              = derivWithin (fun z => w z s.2) (Iio (P.x0 s.2)) (P.x0 s.2) - δ * (-1) :=
            (hLval.derivWithin (uniqueDiffWithinAt_Iio _))
          have h2 : derivWithin (fun x => thetaPer P m δ κ w x s.2) (Ioi (P.x0 s.2)) (P.x0 s.2)
              = derivWithin (fun z => w z s.2) (Ioi (P.x0 s.2)) (P.x0 s.2) - δ * 1 :=
            (hRval.derivWithin (uniqueDiffWithinAt_Ioi _))
          rw [h1, h2]; ring
        rw [hjΘ'] at hjΘ
        nlinarith [hjs, hδpos]
      ·
        have hs_sides : s.1 < P.x0 s.2 ∨ P.x0 s.2 < s.1 := lt_or_gt_of_ne hiface
        obtain ⟨hbq, hcq1, hcq2, hLw⟩ :
            |b s.1 s.2| ≤ M ∧ γ ≤ c s.1 s.2 ∧ c s.1 s.2 ≤ N ∧
              linearOp ε b c w s.1 s.2 ≤ 0 := by
          rcases hs_sides with hlt | hgt
          · have hmem : s ∈ leftOpen P.x0 := ⟨hsx1, hlt⟩
            obtain ⟨h1, h2, h3⟩ := hbL s hmem
            exact ⟨h1, h2, h3, heqL s hmem hwsneg⟩
          · have hmem : s ∈ rightOpen P.x0 := ⟨hgt, hsx2⟩
            obtain ⟨h1, h2, h3⟩ := hbR s hmem
            exact ⟨h1, h2, h3, heqR s hmem hwsneg⟩
        have hwdx : HasDerivAt (fun z => w z s.2) (dx w s.1 s.2) s.1 := by
          rcases hs_sides with hlt | hgt
          · exact hcls.parabolic_m.has_dx s ⟨hsx1, hlt⟩
          · exact hcls.parabolic_p.has_dx s ⟨hgt, hsx2⟩
        have hw2 : HasDerivAt (fun z => dx w z s.2) (dxx w s.1 s.2) s.1 := by
          rcases hs_sides with hlt | hgt
          · exact hcls.parabolic_m.has_dxx s ⟨hsx1, hlt⟩
          · exact hcls.parabolic_p.has_dxx s ⟨hgt, hsx2⟩
        have hwdt : HasDerivAt (fun t => w s.1 t) (dt w s.1 s.2) s.2 := by
          rcases hs_sides with hlt | hgt
          · exact hcls.parabolic_m.has_dt s ⟨hsx1, hlt⟩
          · exact hcls.parabolic_p.has_dt s ⟨hgt, hsx2⟩
        have hwnear : ∀ᶠ z in 𝓝 s.1, HasDerivAt (fun z' => w z' s.2) (dx w z s.2) z := by
          rcases hs_sides with hlt | hgt
          · filter_upwards [Iio_mem_nhds hlt, Ioi_mem_nhds hsx1] with z hz1 hz2
            exact hcls.parabolic_m.has_dx (z, s.2) ⟨hz2, hz1⟩
          · filter_upwards [Ioi_mem_nhds hgt, Iio_mem_nhds hsx2] with z hz1 hz2
            exact hcls.parabolic_p.has_dx (z, s.2) ⟨hz1, hz2⟩
        have hx0cAt : ContinuousAt P.x0 s.2 := hx0c.continuousAt
        have hx0dAt : HasDerivAt P.x0 (deriv P.x0 s.2) s.2 := hx0d s.2
        have hKq : |deriv P.x0 s.2| ≤ K := hx0K s.2
        have hdxv : dx (thetaPer P m δ κ w) s.1 s.2
            = dx w s.1 s.2 - δ * dx (fun x t => foldPer P κ x t) s.1 s.2 :=
          thetaPer_dx (P := P) (m := m) (δ := δ) (κ := κ) hiface hwdx
        have hdxxv : dxx (thetaPer P m δ κ w) s.1 s.2 = dxx w s.1 s.2 :=
          thetaPer_dxx (κ := κ) hiface hwnear hw2
        have hφdt : HasDerivAt (fun t => foldPer P κ s.1 t)
            (dt (fun x t => foldPer P κ x t) s.1 s.2) s.2 :=
          foldPer_dt_of_ne hx0cAt hx0dAt hiface
        have hdtv : dt (thetaPer P m δ κ w) s.1 s.2
            = dt w s.1 s.2 - δ * dt (fun x t => foldPer P κ x t) s.1 s.2 :=
          thetaPer_dt_val (P := P) hwdt hφdt
        have hdxx0 : dxx (fun x t => foldPer P κ x t) s.1 s.2 = 0 :=
          foldPer_dxx_of_ne hiface
        have hLφ : -(ε * (1 + K) + M + N * (2 + κ)) ≤
            linearOp ε b c (fun x t => foldPer P κ x t) s.1 s.2 :=
          linearOp_foldPer_ge (P := P) (κ := κ) (ε := ε) (K := K) (M := M) (N := N)
            (b := b) (c := c) (q := s) hM hNnn hε hs_sides hx0cAt hx0dAt hbq hcq2 hKq
            hs1 hs2 (hinside s.2).1 (hinside s.2).2 hκ.le
        have hid := linearOp_thetaPer_eq (ε := ε) (b := b) (c := c) (q := s)
          hdxv hdxxv hdxx0 hdtv
        have heq : linearOp ε b c (thetaPer P m δ κ w) s.1 s.2 ≤ 0 :=
          linearOp_thetaPer_leb (κ := κ) (δ := δ) (m := m) (γ := γ) (N := N) (M := M)
            (K := K) (ε := ε) (b := b) (c := c) (w := w) (q := s)
            hmlt hδpos hcq1 hLw hLφ (by simpa [hN₁def] using hδ2) hid

        set X : ℝ := min (min (s.1 + 1) (1 - s.1)) (min P.T |s.1 - P.x0 s.2|) with hXdef
        have hXpos : 0 < X := by
          rw [hXdef]
          exact lt_min (lt_min (by linarith) (by linarith))
            (lt_min hT (abs_pos.mpr (sub_ne_zero.mpr hiface)))
        set η : ℝ := X / 2 with hηdef
        have hηpos : 0 < η := by rw [hηdef]; linarith
        have hηX : η ≤ X := by rw [hηdef]; linarith
        have hηx : η ≤ min (s.1 + 1) (1 - s.1) := le_trans hηX (min_le_left _ _)
        have hηT : η ≤ P.T := le_trans hηX (le_trans (min_le_right _ _) (min_le_left _ _))
        have hηne : η ≤ |s.1 - P.x0 s.2| :=
          le_trans hηX (le_trans (min_le_right _ _) (min_le_right _ _))
        have hloc : ∀ q : ℝ × ℝ, |q.1 - s.1| < η → |q.2 - s.2| < η →
            thetaPer P m δ κ w s.1 s.2 ≤ thetaPer P m δ κ w q.1 q.2 := by
          intro q hq1 hq2
          have hq1a : q.1 - s.1 ≤ |q.1 - s.1| := le_abs_self _
          have hq1b : -(q.1 - s.1) ≤ |q.1 - s.1| := neg_le_abs _
          have hqx1 : -1 ≤ q.1 := by
            have h2 : |q.1 - s.1| < s.1 + 1 :=
              lt_of_lt_of_le hq1 (le_trans hηx (min_le_left _ _))
            linarith
          have hqx2 : q.1 ≤ 1 := by
            have h2 : |q.1 - s.1| < 1 - s.1 :=
              lt_of_lt_of_le hq1 (le_trans hηx (min_le_right _ _))
            linarith
          have hq2a : q.2 - s.2 ≤ |q.2 - s.2| := le_abs_self _
          have hq2b : -(q.2 - s.2) ≤ |q.2 - s.2| := neg_le_abs _
          have hq2t : q.2 - s.2 < P.T := lt_of_le_of_lt hq2a (lt_of_lt_of_le hq2 hηT)
          have hq2u : -(q.2 - s.2) < P.T := lt_of_le_of_lt hq2b (lt_of_lt_of_le hq2 hηT)

          have hshift : ∃ σ : ℝ, σ ∈ Icc t₀ S₁ ∧
              thetaPer P m δ κ w q.1 σ = thetaPer P m δ κ w q.1 q.2 := by
            by_cases hlt : q.2 < t₀
            · refine ⟨q.2 + P.T, ⟨by linarith, by linarith [hS₁def]⟩, ?_⟩
              exact thetaPer_periodic (P := P) (m := m) (δ := δ) (κ := κ) (w := w)
                hx0per hcls.periodic (x := q.1) (t := q.2) ⟨hqx1, hqx2⟩
            · by_cases hle : S₁ ≤ q.2
              · refine ⟨q.2 - P.T, ⟨by linarith, by linarith⟩, ?_⟩
                have h := thetaPer_periodic (P := P) (m := m) (δ := δ) (κ := κ) (w := w)
                  hx0per hcls.periodic (x := q.1) (t := q.2 - P.T) ⟨hqx1, hqx2⟩
                rw [show q.2 - P.T + P.T = q.2 by ring] at h
                exact h.symm
              · exact ⟨q.2, ⟨not_lt.mp hlt, le_of_lt (not_le.mp hle)⟩, rfl⟩
          obtain ⟨σ, hσmem, hσeq⟩ := hshift
          have hmin' := hminS_all (q.1, σ) ⟨⟨hqx1, hqx2⟩, hσmem⟩
          rw [← hσeq]
          exact hmin'
        have hdxη : ∀ y ∈ Ioo (s.1 - η) (s.1 + η),
            HasDerivAt (fun z => thetaPer P m δ κ w z s.2)
              (dx (thetaPer P m δ κ w) y s.2) y := by
          intro y hy
          have hylt : |y - s.1| < η := by
            rw [abs_lt]; constructor <;> [linarith [hy.1]; linarith [hy.2]]
          have hyabs : |y - s.1| < |s.1 - P.x0 s.2| := lt_of_lt_of_le hylt hηne
          have hyne : y ≠ P.x0 s.2 := by
            rcases hs_sides with hlt | hgt
            · have := (lt_of_abs_sub_lt_abs_sub hyabs).1 hlt; linarith
            · have := (lt_of_abs_sub_lt_abs_sub hyabs).2 hgt; linarith
          have hyin : -1 < y ∧ y < 1 := by
            constructor
            · have h1 : -(y - s.1) ≤ |y - s.1| := neg_le_abs _
              have h2 : |y - s.1| < s.1 + 1 := lt_of_lt_of_le hylt (le_trans hηx (min_le_left _ _))
              linarith
            · have h1 : y - s.1 ≤ |y - s.1| := le_abs_self _
              have h2 : |y - s.1| < 1 - s.1 := lt_of_lt_of_le hylt (le_trans hηx (min_le_right _ _))
              linarith
          have hwdy : HasDerivAt (fun z => w z s.2) (dx w y s.2) y := by
            rcases hs_sides with hlt | hgt
            · have hys : y < P.x0 s.2 := (lt_of_abs_sub_lt_abs_sub hyabs).1 hlt
              exact hcls.parabolic_m.has_dx (y, s.2) ⟨hyin.1, hys⟩
            · have hys : P.x0 s.2 < y := (lt_of_abs_sub_lt_abs_sub hyabs).2 hgt
              exact hcls.parabolic_p.has_dx (y, s.2) ⟨hys, hyin.2⟩
          have hcomb : HasDerivAt (fun z => thetaPer P m δ κ w z s.2)
              (dx w y s.2 - δ * dx (fun x t => foldPer P κ x t) y s.2) y :=
            (hwdy.sub_const m).sub
              ((foldPer_hasDerivAt_x (P := P) (κ := κ) hyne).const_mul δ)
          rw [thetaPer_dx (P := P) (m := m) (δ := δ) (κ := κ) hyne hwdy]
          exact hcomb
        have hdxx' : HasDerivAt (fun y => dx (thetaPer P m δ κ w) y s.2)
            (dxx (thetaPer P m δ κ w) s.1 s.2) s.1 :=
          thetaPer_hasDerivAt_dxx (κ := κ) hiface hwnear hw2
        have hdt' : HasDerivAt (fun t => thetaPer P m δ κ w s.1 t)
            (dt (thetaPer P m δ κ w) s.1 s.2) s.2 :=
          thetaPer_hasDerivAt_dt (P := P) hwdt hφdt
        have hpos := linearOp_pos_of_neg_interior_min' (ε := ε) (b := b) (c := c)
          (Θ := thetaPer P m δ κ w) (p := s) (η := η) hε hηpos hloc hdxη hdxx' hdt' hsneg
          (by linarith)
        linarith

  have h1 : 0 ≤ thetaPer P m δ κ w r.1 r.2 := hkey r hrW
  have h2 : thetaPer P m δ κ w r.1 r.2 = -(δ * foldPer P κ r.1 r.2) := by
    show (w r.1 r.2 - m) - δ * foldPer P κ r.1 r.2 = _
    rw [← hmdef]; ring
  rw [h2] at h1
  have h3 : foldPer P κ r.1 r.2 ≤ 0 := by nlinarith [h1, hδpos]
  have h4 : κ ≤ foldPer P κ r.1 r.2 := by
    simp only [foldPer]; linarith [abs_nonneg (r.1 - P.x0 r.2)]
  linarith

theorem deriv_periodic_of_periodic {f : ℝ → ℝ} {c : ℝ} (h : ∀ t, f (t + c) = f t) (x : ℝ) :
    deriv f (x + c) = deriv f x := by
  have heq : (fun s => f (s + c)) = f := funext h
  have h1 : deriv (fun s => f (s + c)) x = deriv f (x + c) := deriv_comp_add_const f c x
  rw [heq] at h1
  exact h1.symm

theorem periodic_damped_proof : ∀ (P : EquationData) (ε : ℝ) (bm bp cm cp w : Function2),
    PhysicalGeometry P → ContDiff ℝ 1 P.x0 → 0 < ε →
    PeriodicClass P w → PeriodicDriftBound P bm bp → PositiveZeroOrder P cm cp →
    NegativeJumpOn P w univ →
    (∀ t : ℝ, 0 ≤ w (-1) t ∧ 0 ≤ w 1 t) →
    (∀ p ∈ leftOpen P.x0, linearOp ε bm cm w p.1 p.2 ≤ 0) →
    (∀ p ∈ rightOpen P.x0, linearOp ε bp cp w p.1 p.2 ≤ 0) →
    ∀ p ∈ closedStrip, 0 ≤ w p.1 p.2 := by
  intro P ε bm bp cm cp w hgeom hx0 hε hcls hdrift hpos hjump hbdy hm hp
  obtain ⟨M, hMnn, hbL', hbR'⟩ := hdrift
  obtain ⟨γ, hγpos, hcL, hcR⟩ := hpos
  obtain ⟨hx0diff, hx0derivcont⟩ := contDiff_one_iff_deriv.mp hx0
  have hx0d : ∀ t, HasDerivAt P.x0 (deriv P.x0 t) t := fun t => (hx0diff t).hasDerivAt

  obtain ⟨K, hK0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0:ℝ) P.T) hx0derivcont.continuousOn
  have hderivper : Function.Periodic (deriv P.x0) P.T :=
    deriv_periodic_of_periodic hgeom.interface_periodic
  have hK : ∀ t : ℝ, |deriv P.x0 t| ≤ K := by
    intro t
    obtain ⟨n, hn⟩ : ∃ n : ℤ, t - (n : ℝ) * P.T ∈ Icc (0:ℝ) P.T := by
      refine ⟨⌊t / P.T⌋, ?_⟩
      have hT := hgeom.period_pos
      constructor
      · have h1 : (⌊t / P.T⌋ : ℝ) * P.T ≤ t := by
          have h2 := mul_le_mul_of_nonneg_right (Int.floor_le (t / P.T)) hT.le
          rwa [div_mul_cancel₀ _ hT.ne'] at h2
        linarith
      · have h1 : t < ((⌊t / P.T⌋ : ℝ) + 1) * P.T := by
          have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / P.T)) hT
          rwa [div_mul_cancel₀ _ hT.ne'] at h2
        nlinarith
    have hper : Function.Periodic (deriv P.x0) ((n : ℝ) * P.T) :=
      Function.Periodic.int_mul hderivper n
    have hval : deriv P.x0 (t - (n : ℝ) * P.T) = deriv P.x0 t :=
      Function.Periodic.sub_eq hper t
    rw [← hval]
    exact hK0 _ hn
  have hKnn : 0 ≤ K := by
    have h := hK 0
    linarith [abs_nonneg (deriv P.x0 0)]

  have hredL : ∀ q ∈ leftOpen P.x0, |mergeL P bm bp q.1 q.2| ≤ M ∧
      γ ≤ min (mergeL P cm cp q.1 q.2) γ ∧ min (mergeL P cm cp q.1 q.2) γ ≤ γ := by
    intro q hq
    have hbq : mergeL P bm bp q.1 q.2 = bm q.1 q.2 := mergeL_left hq
    have hcq : mergeL P cm cp q.1 q.2 = cm q.1 q.2 := mergeL_left hq
    exact ⟨by rw [hbq]; exact hbL' q hq, le_min (by rw [hcq]; exact hcL q hq) le_rfl,
      min_le_right _ _⟩
  have hredR : ∀ q ∈ rightOpen P.x0, |mergeL P bm bp q.1 q.2| ≤ M ∧
      γ ≤ min (mergeL P cm cp q.1 q.2) γ ∧ min (mergeL P cm cp q.1 q.2) γ ≤ γ := by
    intro q hq
    have hbq : mergeL P bm bp q.1 q.2 = bp q.1 q.2 := mergeL_right hq
    have hcq : mergeL P cm cp q.1 q.2 = cp q.1 q.2 := mergeL_right hq
    exact ⟨by rw [hbq]; exact hbR' q hq, le_min (by rw [hcq]; exact hcR q hq) le_rfl,
      min_le_right _ _⟩
  have heqL : ∀ q ∈ leftOpen P.x0,
      w q.1 q.2 < 0 →
      linearOp ε (mergeL P bm bp) (fun x t => min (mergeL P cm cp x t) γ) w q.1 q.2 ≤ 0 := by
    intro q hq hwneg
    have hcq : mergeL P cm cp q.1 q.2 = cm q.1 q.2 := mergeL_left hq
    have hbq : mergeL P bm bp q.1 q.2 = bm q.1 q.2 := mergeL_left hq
    have hsplit : linearOp ε (mergeL P bm bp) (fun x t => min (mergeL P cm cp x t) γ) w q.1 q.2
        = linearOp ε (mergeL P bm bp) (mergeL P cm cp) w q.1 q.2
          + (mergeL P cm cp q.1 q.2 - min (mergeL P cm cp q.1 q.2) γ) * w q.1 q.2 := by
      simp only [linearOp]; ring
    have hbase : linearOp ε (mergeL P bm bp) (mergeL P cm cp) w q.1 q.2 ≤ 0 := by
      have h := hm q hq
      simp only [linearOp, hbq, hcq] at h ⊢
      exact h
    have hd2 : (mergeL P cm cp q.1 q.2 - min (mergeL P cm cp q.1 q.2) γ) * w q.1 q.2 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (by linarith [min_le_left (mergeL P cm cp q.1 q.2) γ]) hwneg.le
    rw [hsplit]; linarith
  have heqR : ∀ q ∈ rightOpen P.x0,
      w q.1 q.2 < 0 →
      linearOp ε (mergeL P bm bp) (fun x t => min (mergeL P cm cp x t) γ) w q.1 q.2 ≤ 0 := by
    intro q hq hwneg
    have hcq : mergeL P cm cp q.1 q.2 = cp q.1 q.2 := mergeL_right hq
    have hbq : mergeL P bm bp q.1 q.2 = bp q.1 q.2 := mergeL_right hq
    have hsplit : linearOp ε (mergeL P bm bp) (fun x t => min (mergeL P cm cp x t) γ) w q.1 q.2
        = linearOp ε (mergeL P bm bp) (mergeL P cm cp) w q.1 q.2
          + (mergeL P cm cp q.1 q.2 - min (mergeL P cm cp q.1 q.2) γ) * w q.1 q.2 := by
      simp only [linearOp]; ring
    have hbase : linearOp ε (mergeL P bm bp) (mergeL P cm cp) w q.1 q.2 ≤ 0 := by
      have h := hp q hq
      simp only [linearOp, hbq, hcq] at h ⊢
      exact h
    have hd2 : (mergeL P cm cp q.1 q.2 - min (mergeL P cm cp q.1 q.2) γ) * w q.1 q.2 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (by linarith [min_le_left (mergeL P cm cp q.1 q.2) γ]) hwneg.le
    rw [hsplit]; linarith
  exact periodic_min_principle (P := P) (ε := ε) (γ := γ) (N := γ) (M := M) (K := K) (κ := 1)
    hε hγpos le_rfl hMnn one_pos hKnn hgeom.period_pos hgeom.interface_periodic
    hgeom.interface_continuous hx0d hK hgeom.interface_inside hredL hredR hcls hbdy hjump
    heqL heqR

end Rev126ReviewPlanD4
