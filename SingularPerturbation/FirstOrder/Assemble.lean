import SingularPerturbation.FirstOrder.A1UxiZero
import SingularPerturbation.FirstOrder.ClosedTime

open Set Filter Diplom
open scoped Topology
open DiplomPhysical.Pullback.FirstMatch DiplomPhysical.Pullback.LayerSourceJet DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR12 DiplomPhysical.Pullback.HalfLineResponse DiplomPhysical.Pullback.WeightedSource
namespace DiplomPhysical.Pullback.ConditionalAssembly
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
set_option maxHeartbeats 4000000 in
theorem left_G2_of_spatial_jets (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (t : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    let b := ubarM P φm E
    let l := QlayM P φm φp Qm Qp E
    let Y := fun z => l 1 z t
    let d := slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t
    ∃ ρ > 0, ρ ≤ E ∧ ∀ δ : ℝ, 0 < δ → δ ≤ ρ →
      (HasDerivWithinAt (Uxi b l 1 P.x0 ξ t) (d+deriv Y ξ) (Icc 0 δ) 0 →
       HasDerivWithinAt (Uxixi b l 1 P.x0 ξ t) (deriv (deriv Y) ξ) (Icc 0 δ) 0 →
       HasDerivWithinAt (G2 P.Am P.fm b l 1 P.x0 ξ t) 0 (Icc 0 δ) 0) := by
  intro b l Y d
  let x := P.x0 t
  let u := φm x t + Qm ξ t
  let a := P.Am u x t 0
  let f := P.fm u x t 0
  let au := derivWithin (fun z => P.Am z x t 0) (Icc P.stateLo P.stateHi) u
  let ax := derivWithin (fun z => P.Am u z t 0) (Icc (-1) x) x
  let ae := derivWithin (fun z => P.Am u x t z) (Icc 0 E) 0
  let Φ := deriv (fun z => Qm z t) ξ
  let v := deriv P.x0 t
  let R := Vm P E φm t
  let H := Hm P E φm Qm ξ t
  let W := fun z => leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E) z t
  let A := fun s => P.Am (UintFun b l 1 P.x0 ξ t s) (x+s*ξ) t s
  let X := Uxi b l 1 P.x0 ξ t
  obtain ⟨δA,hδA,hEA,hA⟩ := A1Path406.Am_path_hasDerivWithinAt' i q i.hE t hξ
  obtain ⟨δf,hδf,_,hf⟩ := A1Fterm2.sfm_path_hasDerivWithinAt_Icc i q i.hE t hξ
  refine ⟨min δA δf, lt_min hδA hδf, (min_le_left ..).trans hEA, ?_⟩
  intro δ _hδ hδρ hX hXX
  have hA' : HasDerivWithinAt A (au*(ξ*d+R+Y ξ)+ax*ξ+ae) (Icc 0 δ) 0 := hA.mono (Icc_subset_Icc_right (hδρ.trans (min_le_left ..)))
  have hf' := hf.mono (Icc_subset_Icc_right (hδρ.trans (min_le_right ..)))
  have ht := Ut2Probe.sqUt2_left_closed i q t hξ δ
  have hv := (((hasDerivAt_id (0:ℝ)).mul_const v).hasDerivWithinAt (s := Icc 0 δ)).mul hX
  have h := ((((hXX.sub (hA'.mul hX)).add hv).sub ht).sub hf')
  have h0 : A 0 = a := by
    change P.Am (UintFun b l 1 P.x0 ξ t 0) (x+0*ξ) t 0 = a
    rw [zero_mul,add_zero, A1Loc.UintFun_zero_val i q]
  have hΦ : X 0 = Φ := A1UxiZero.Uxi_zero t ξ
  have hj := (physical_first_order_of_fixed i q).minus.spatial t
  have hYW (z : ℝ) (hz : z < 0) : deriv Y z = W z := ((hj z hz.le).1.hasDerivAt (Iic_mem_nhds hz)).deriv
  have hnear : deriv Y =ᶠ[𝓝 ξ] W := by
    filter_upwards [Iio_mem_nhds hξ] with z hz
    exact hYW z hz
  have hYY : deriv (deriv Y) ξ = au*Φ*Y ξ + a*deriv Y ξ+H := by
    rw [hnear.deriv_eq,hYW ξ hξ]
    exact ((hj ξ hξ.le).2.hasDerivAt (Iic_mem_nhds hξ)).deriv
  have hne := (i.h.sign_m (x,t) (show (x,t) ∈ leftClosed P.x0 from ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩)).ne'
  have hH : H = (au*(ξ*d+R) + ξ*ax+ae-v)*Φ + a*d + f := sideSource_eq (S := Icc (-1) x) (Y := Icc P.stateLo P.stateHi) (E := E) (ξ := ξ) (v := R) (speed := v) (q := Qm ξ t) (Φ := Φ) hne
  change HasDerivWithinAt (G2 P.Am P.fm b l 1 P.x0 ξ t) _ (Icc 0 δ) 0 at h
  convert h using 1
  change 0 = deriv (deriv Y) ξ - ((au*(ξ*d+R+Y ξ)+ax*ξ+ae)*X 0 + A 0*(d+deriv Y ξ)) + ((1*v)*X 0 + (0*v)*(d+deriv Y ξ)) - 0 - f
  rw [hYY,hH,hΦ,h0]
  ring
end DiplomPhysical.Pullback.ConditionalAssembly
