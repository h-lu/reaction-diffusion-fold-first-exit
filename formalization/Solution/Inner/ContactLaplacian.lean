module

public import Solution.Inner.PastDistance

@[expose] public section

/-! # A square-root rate for the diffusive part throughout the passage -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t θ M C d K : ℝ} {n : ℕ} {x : Input} {z : Contact} {r : Run} {v w : X}

def lapFactor {b : ℝ} (S : StripData ip D b) (J : LagRates) (ρ M : ℝ)
    (H : SpatialWindow ip) (A : OperatorWindow ip) :=
  2*actualHeat H A b + pastFactor S J ρ M + 2*reducedHeat H M

lemma contact_laplacian (h : Entry S J q₀ n e x z r) (H : SpatialWindow ip)
    (A : OperatorWindow ip) (u : UniformPath ip B.b M)
    (hc : chartOK p n (buildChart ip.rp.fc n) B) (he : e < A.E) (he' : e ≤ H.E)
    (hb : e ≤ B.b/8) (ht : θ/e ≤ r.t) (hd : η e ≤ 1/4) (hb' : η e ≤ B.b/4)
    (hs : trackingCut S J B.ρ * η e^2 ≤ η e/2) (hw : |θ-z.T| ≤ η e*Real.sqrt (η e))
    (hl : lap p (r.v (θ/e)) v) :
    let g := buildChart ip.rp.fc n
    ‖v - (z.V - slow p n g z.v)‖ ≤ lapFactor S J B.ρ M H A * Real.sqrt (η e) := by
  have hp : 0 < η e := Real.rpow_pos_of_pos h.he.1 _
  have h₁ : Real.sqrt (η e) ≤ 1 := Real.sqrt_le_one.mpr (by linarith only [hd])
  have h₂ : |θ-z.T| ≤ η e := hw.trans (mul_le_of_le_one_right hp.le h₁)
  have h₃ := lap_difference h H A u hc he he' hb ht hp
    (by linarith only [h.red.lo,hb',(abs_le.mp h₂).1])
    (by linarith only [h.red.lo,hb',h.hb.1]) hl
  have h₄ := past_distance h u hp hd rfl hb' hs hw
  have h₅ := mul_le_mul_of_nonneg_left h₄ (inv_nonneg.mpr hp.le)
  rw [← mul_assoc (pastFactor _ _ _ _),mul_comm (pastFactor _ _ _ _) (η e),
    mul_assoc (η e),inv_mul_cancel_left₀ hp.ne'] at h₅
  intro g
  dsimp only at h₃
  unfold lapFactor
  rw [add_mul,add_mul]
  exact h₃.trans (add_le_add (add_le_add le_rfl h₅) le_rfl)

end FoldExit.Inner
