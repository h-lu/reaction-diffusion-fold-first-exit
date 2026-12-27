module

public import Solution.ReducedError.PathTransfer

@[expose] public section

/-! # A uniform neighborhood for testing both stationary minima -/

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

def minimum (fc : FoldChartParams p) (n : ℕ) (w : X) :=
  let g := buildChart fc n
  g.hgt (g.fold w) w

def atFold (fc : FoldChartParams p) (n : ℕ) (w : X) := flat (minimum fc n w)+w

lemma fold_average (hz : avg w = 0) (fc : FoldChartParams p) (n : ℕ) :
    avg (atFold fc n w) = minimum fc n w ∧ Q (atFold fc n w) = w := by
  have ha : avg (atFold fc n w) = minimum fc n w := by
    rw [atFold,show ∀ u v : X, avg (u+v) = avg u + avg v from fun _ _ => rfl,avg_flat,hz,add_zero]
  exact ⟨ha,by rw [Q,ha,atFold,add_sub_cancel_left]⟩

lemma minimum_size (fc : FoldChartParams p) (n : ℕ) (hw : ‖w‖ < fc.Z_c) :
    |minimum fc n w| ≤ 2*fc.fb.C_z*‖w‖ := by
  have h := hgt_min_lipschitz fc n hw (show ‖(0:X)‖ < fc.Z_c by rw [norm_zero]; exact fc.hZ_pos)
  have hc := chartOK_buildChart fc n (B:=⟨0,0,0,0⟩) (by simp [fc.hA_pos]) fc.hV_pos
  rwa [hc.2.2.2.1,hc.2.2.2.2.1,sub_zero,sub_zero] at h

structure Patch (ip : IncomingParams p) (D : LagBall ip) (δ L : ℝ) : Prop where
  pos : 0 < δ
  small : δ ≤ ip.rp.fc.Z_c
  lip : 0 < L
  fold : ∀ {w y : X}, avg w = 0 → avg y = 0 → ‖w‖ < δ → ‖y‖ < δ →
    |(buildChart ip.rp.fc 0).fold w - (buildChart ip.rp.fc 0).fold y| ≤ L*‖w-y‖
  curve : ∀ n, ∀ {w : X}, ‖w‖ < δ →
    |(buildChart ip.rp.fc n).fold w| < D.R ∧ ‖atFold ip.rp.fc n w‖ < D.R

lemma patch_exists (ha : admissible p) (D : LagBall ip) :
    ∃ δ L, Patch ip D δ L := by
  obtain ⟨s,hs,_,L,hL,hl⟩ := chart_fold_lip_ball ip ha
  have hc : 0 < ip.rp.C_f := by
    rw [ip.rp.hC_f_eq]
    have := ip.rp.fc.fb.hC_a0_pos
    have := ip.rp.fc.fb.hC_z_pos
    positivity
  let K := 2*ip.rp.fc.fb.C_z+1
  have hk : 0 < K := by have := ip.rp.fc.fb.hC_z_pos; unfold K; positivity
  have hR := D.hR
  have hZ := ip.rp.fc.hZ_pos
  let δ := min (min ip.rp.fc.Z_c s) (min (D.R/ip.rp.C_f) (D.R/K))
  have hz : δ ≤ ip.rp.fc.Z_c := (min_le_left _ _).trans (min_le_left _ _)
  have hs' : δ ≤ s := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨δ,L,by unfold δ; positivity,hz,hL,?_,?_⟩
  · intro w y hw hy hw' hy'
    exact hl 0 (proj_zero w) hw (hw'.trans_le hs') (proj_zero y) hy (hy'.trans_le hs')
  intro n w hw
  have h₁ := chart_fold_norm_le ip.rp.fc n (hw.trans_le hz)
  rw [← ip.rp.hC_f_eq] at h₁
  refine ⟨h₁.trans_lt ((lt_div_iff₀' hc).mp
    (hw.trans_le ((min_le_right _ _).trans (min_le_left _ _)))),?_⟩
  refine (norm_add_le _ _).trans_lt (lt_of_le_of_lt ?_ ((lt_div_iff₀' hk).mp
    (hw.trans_le ((min_le_right _ _).trans (min_le_right _ _)))))
  rw [Spectral.norm_flat]
  unfold K
  linarith only [minimum_size ip.rp.fc n (hw.trans_le hz)]

lemma Patch.equil (h : Patch ip D δ L) (hp : proj n w = w) (hz : avg w = 0) (hw : ‖w‖ < δ) :
    let g := buildChart ip.rp.fc n
    let y := atFold ip.rp.fc n w
    Equilibrium ip n (g.fold w) (g.U (g.fold w) y) y := by
  obtain ⟨hy,_,he,_⟩ := fold_point_spec ip.rp.fc n hp hz (hw.trans_le h.small)
  exact graph_equilibrium D hy (h.curve n hw).1 (h.curve n hw).2 he

end FoldExit.ReducedError
