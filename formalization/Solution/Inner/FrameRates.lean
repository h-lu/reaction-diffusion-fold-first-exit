module

public import Solution.Inner.FrameDistance

@[expose] public section

/-! # Quantitative variation of the two reaction rates -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {fc : FoldChartParams p} {ip : IncomingParams p} {n : ℕ}
    {g : Chart} {s t e a b K Y M C d : ℝ} {u v w y V W : X} {z : Contact} {r : Run}

def stepCost (A : OperatorWindow ip) (K Y : ℝ) :=
  A.Fbound * (max 1 Y)^2 + A.Fbound*K*max 1 Y

def fieldCost (A : OperatorWindow ip) (K Y : ℝ) := 1 + A.Gbound*(Y+K)

def baseCost (A : OperatorWindow ip) (Y M : ℝ) :=
  max (A.Fbound*max 1 Y) (M+slowSize ip+slowSize ip)

lemma Frame.response (h : Frame ip n z b) (A : OperatorWindow ip)
    (h₀ : ‖(buildChart ip.rp.fc n).lower z.v‖ < ip.R_inc)
    (hy : ‖y‖ ≤ Y) (hV : ‖z.V‖ ≤ M) :
    let g := buildChart ip.rp.fc n
    max ‖firstResponse p n (g.U b z.v) z.v y‖ ‖baseRate p n g z b‖ ≤ baseCost A Y M := by
  intro g
  have hs : ‖FoldExit.slow p n g z.v‖ ≤ slowSize ip := by
    have hv := h.slow
    exact slowSize_bound ip n ⟨le_rfl,ip.he_safe_pos.le⟩ h₀ hv
  have hf := slowSize_bound ip n ⟨le_rfl,ip.he_safe_pos.le⟩ h.fast h.slow
  exact max_le_max (firstResponse_bound A h.fast h.slow n hy)
    ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hV hs)) hf))

lemma CloseFrame.response (h : CloseFrame ip n z b e u v V Y d)
    (H : SurfaceBounds ip.rp.fc K) (A : OperatorWindow ip) :
    let g := buildChart ip.rp.fc n
    let y := normal g e u v
    ‖reactionStep p n g e u v - firstResponse p n (g.U b z.v) z.v y‖ ≤ stepCost A K Y*d := by
  intro g y
  have hs := response_error (n := n) A h.param h.fast h.slow h.graph h.bound
  have hh := response_change A h.graph h.slow h.frame.fast h.frame.slow n h.bound (h.changes H).1
  have := A.hF
  unfold stepCost
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (firstResponse p n (g.U (avg u) v) v y) _).trans
    (add_le_add (hs.trans (mul_le_mul_of_nonneg_left h.small (by positivity))) (hh.trans_eq (by ring)))

lemma CloseFrame.rate (h : CloseFrame ip n z b e u v V Y d)
    (H : SurfaceBounds ip.rp.fc K) (A : OperatorWindow ip) :
    ‖V - baseRate p n (buildChart ip.rp.fc n) z b‖ ≤ fieldCost A K Y*d := by
  let g := buildChart ip.rp.fc n
  have he : V - baseRate p n g z b =
      (V-G p n e u v-(z.V-slow p n g z.v))+(G p n e u v-source p n g b z.v) := by
    unfold baseRate
    abel
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add h.diffusion (h.slow_force H A)).trans_eq (by
    unfold fieldCost
    ring))

end FoldExit.Inner
