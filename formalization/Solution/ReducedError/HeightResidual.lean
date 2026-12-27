module

public import Solution.ReducedError.StaticResidual

public section

/-! # Turning the static residual into a vertical error in the height curve -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.ReducedError
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity MeasureTheory
variable {p : Model} {k i j n N : ℕ} {d s t T C L A K M R e : ℝ}
    {w y : X} {u v f g : ℝ → X}
variable {a : ℝ}
open FoldExit.Inner hiding amplitude
variable {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
  {J : LagRates} {q₀ E : ℝ} {x : Input} {r : Run} {z : Contact} {m : Family}
open FoldExit.Smoothing
variable {l : ℕ} {b β θ : ℝ}
variable {φ : Reaction} {w' y' : X} {e' : ℝ}
variable {U : Set Input} {δ : ℝ}
open FoldExit.Tails
variable {γ α c d₀ : ℝ} {r' : Run}
open FoldExit.LocalFlow
variable {v₀ u₀ z₀ w₀ : X}
open FoldExit.Dual
variable {F G H U₁ V₁ F₁ G₁ : ℝ → ℝ} {σ τ η₀ : ℝ}
open FoldExit.Convolution
variable {P : ℝ × ℝ → Prop} {B₁ B₂ A₁ A₂ : ℝ}
variable {i₁ i₂ : Kind}
variable {I : Branch}
open FoldExit.Leakage
open FoldExit.Recovery
variable {z' : Contact} {g₀ : Chart}
variable {gp : GraphParams p} {fc : FoldChartParams p} {n' : ℕ} {a' : ℝ}

lemma coordinate_A (ha : |a| < fc.A_c) : |a| < fc.fb.A₀ :=
  by linarith only [ha,fc.hA_eq,fc.hA_pos]

lemma coordinate_V (hv : ‖y‖ < fc.V_c) : ‖y‖ < fc.fb.V₀ :=
  by linarith only [hv,fc.hV_eq,fc.hV_pos]

lemma coordinate_avg (hv : ‖y‖ < fc.V_c) : |avg y| < fc.fb.V₀ :=
  (Observation.mean_le _).trans_lt (coordinate_V hv)

lemma graph_zero (ha : |a| < fc.A_c) (hp : proj n w = w) (hz : avg w = 0) (hw : ‖w‖ < fc.Z_c) :
    let b := (buildChart fc n).hgt a w
    |b| < fc.fb.V₀ ∧ residual fc n a (flat b + w) = 0 := by
  intro b
  have hc := chartOK_buildChart fc n (B:=⟨0,0,0,0⟩) (by simp [fc.hA_pos]) fc.hV_pos
  have h := (hc.2.2.2.2.2.1 w hp hz hw).2.2.2 a ha
  have hv : ‖flat b+w‖ < fc.V_c := h.1.2.1
  have hh : avg (flat b+w) = b := by
    rw [show ∀ u v : X, avg (u+v) = avg u + avg v from fun _ _ => rfl,avg_flat,hz,add_zero]
  exact ⟨hh ▸ coordinate_avg hv,(speed_eq_zero_iff_statRes_eq_zero fc.fb.hL fc.fb.gp n
    (buildChart fc n) rfl ((coordinate_A ha).trans_le fc.fb.hA₀_le)
    ((coordinate_V hv).trans_le fc.fb.hV₀_le)).mp h.2.1⟩

lemma from_residual (ha : |a| < fc.A_c) (hp : proj n w = w) (hz : avg w = 0)
    (hw : ‖w‖ < fc.Z_c) (hb : |b| < fc.fb.V₀) :
    |b - (buildChart fc n).hgt a w| ≤ 2*|residual fc n a (flat b + w)| := by
  let c := (buildChart fc n).hgt a w
  let f := fun b => residual fc n a (flat b+w)
  let Φ := fun b => b + f b
  obtain ⟨hc,he⟩ := graph_zero ha hp hz hw
  have hder (s : ℝ) (hs : s ∈ Ioo (-fc.fb.V₀) fc.fb.V₀) :
      DifferentiableAt ℝ Φ s ∧ ‖deriv Φ s‖ ≤ 1/2 := by
    have hcd : ContDiffAt ℝ 5 f s :=
      (fc.fb.hres_cd_az n a s w (coordinate_A ha) (abs_lt.mpr hs)
        (hw.trans_le fc.hZ_le_Z0)).comp s ((contDiffAt_const (c:=(a,w))).prodMk contDiffAt_id)
    have hd := hcd.differentiableAt (by norm_num)
    refine ⟨differentiableAt_id.add hd,?_⟩
    have hD : deriv Φ s = 1 + deriv f s := ((hasDerivAt_id s).add hd.hasDerivAt).deriv
    have hdb : deriv f s ∈ Icc (-(3/2):ℝ) (-(1/2)) :=
      fc.fb.hres_db n a s w (coordinate_A ha) (abs_lt.mpr hs) (hw.trans_le fc.hZ_le_Z0) hz
    rw [hD,Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [hdb.1,hdb.2]
  have h := (convex_Ioo (-fc.fb.V₀) fc.fb.V₀).norm_image_sub_le_of_norm_deriv_le
    (fun s hs => (hder s hs).1) (fun s hs => (hder s hs).2) (abs_lt.mp hc) (abs_lt.mp hb)
  change f c = 0 at he
  change ‖b+f b-(c+f c)‖ ≤ _ at h
  rw [he,add_zero,Real.norm_eq_abs,Real.norm_eq_abs] at h
  have ht := abs_sub_le b (b+f b) c
  rw [sub_add_cancel_left,abs_neg] at ht
  change |b-c| ≤ 2*|f b|
  linarith only [h,ht]

lemma Equilibrium.vertical (h : Equilibrium ip n a w y)
    (hp : proj n' y' = y') (hz : avg y' = 0) (hy : ‖y'‖ < ip.rp.fc.Z_c)
    (hd : ‖FoldExit.F p n 0 w y - FoldExit.F p n' 0 w y‖ ≤ δ) :
    |avg y - (buildChart ip.rp.fc n').hgt a y'| ≤
      2*(ip.rp.fc.fb.C_z * ‖y'-Q y‖ + 2*δ) := by
  have hb := coordinate_avg (fc:=ip.rp.fc) h.inside.2.1
  refine (from_residual h.coord hp hz hy hb).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hl := ip.rp.fc.fb.hres_lip_z n' a (avg y) y' (Q y) (coordinate_A h.coord)
    hb (hy.trans_le ip.rp.fc.hZ_le_Z0) (h.inside.2.2.trans_le ip.rp.fc.hZ_le_Z0) hz (avg_Q _)
  rw [split_avg] at hl
  have ht := abs_sub_le (residual ip.rp.fc n' a (flat (avg y)+y')) (residual ip.rp.fc n' a y) 0
  rw [sub_zero,sub_zero] at ht
  exact ht.trans (add_le_add hl (h.error hd))

end FoldExit.ReducedError
