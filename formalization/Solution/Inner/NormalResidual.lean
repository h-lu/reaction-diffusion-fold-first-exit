module

public import Solution.Inner.FrameRates

@[expose] public section

/-! # The linear stable forcing at a frozen point and the actual error -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {fc : FoldChartParams p} {ip : IncomingParams p} {n : ℕ}
    {g : Chart} {s t e a b K Y M C d : ℝ} {u v w y V W : X} {z : Contact} {r : Run}

def normalCost (A : OperatorWindow ip) (K Y M : ℝ) :=
  stepCost A K Y + (K*max (stepCost A K Y) (fieldCost A K Y) + K*baseCost A Y M)

lemma normalCost_nonneg (A : OperatorWindow ip) (hK : 0 ≤ K) (_hY : 0 ≤ Y)
    (_hM : 0 ≤ M) : 0 ≤ normalCost A K Y M := by
  have := A.hF
  have := A.hG
  have := slowSize_pos ip
  unfold normalCost stepCost fieldCost baseCost
  positivity

lemma Frame.linear (h : Frame ip n z b) (A : OperatorWindow ip) (y : X) :
    let g := buildChart ip.rp.fc n
    alongSurface g b z.v (firstResponse p n (g.U b z.v) z.v y) (baseRate p n g z b) =
      drift p n g z b + stable p n g z b y := by
  intro g
  let T := transOp p ip.rp.fc.fb.hL ip.rp.fc.fb.gp n b z.v
  have ht : DifferentiableAt ℝ (surface g) (b,z.v) :=
    (contDiffAt_graphU_five ip.rp.fc.fb.hL ip.rp.fc.fb.gp n b
      (hist_mem.mp (domain_hist h.valid))).differentiableAt (by norm_num)
  rw [alongSurface_eq ht,firstResponse_eq A h.fast h.slow]
  let f := F₁ p n (g.U b z.v) z.v
  let L := fderiv ℝ (fun x => F p n 0 x z.v) (g.U b z.v)
  let D := fderiv ℝ (g.fluct b) z.v (baseRate p n g z b)
  change T (f+L y)-D = T f-D+T (L y)
  rw [map_add]
  abel

lemma CloseFrame.normal_error (h : CloseFrame ip n z b e u v V Y d)
    (H : SurfaceBounds ip.rp.fc K) (A : OperatorWindow ip)
    (h₀ : ‖(buildChart ip.rp.fc n).lower z.v‖ < ip.R_inc) (hV : ‖z.V‖ ≤ M) :
    let g := buildChart ip.rp.fc n
    let y := normal g e u v
    ‖normalSource p n g e u v V - (drift p n g z b + stable p n g z b y)‖ ≤
      normalCost A K Y M*d := by
  intro g y
  have hs := H.jets n _ (domain_hist h.path)
  have ht := alongSurface_change (hs.first (by decide)) (h.changes H).2
    (h.response H A) (h.rate H A) (h.frame.response A h₀ h.bound hV)
  rw [h.frame.linear A,alongSurface_eq (hs.diff (by decide)),← max_mul_of_nonneg _ _ h.pos.le] at ht
  exact ht.trans_eq (by unfold normalCost; ring)

end FoldExit.Inner
