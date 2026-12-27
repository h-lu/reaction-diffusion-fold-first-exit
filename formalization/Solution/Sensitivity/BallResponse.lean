module

public import Solution.Sensitivity.ResponseContinuity

public section

/-! # Joint continuity of the reduced derivative on the entrance ball -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Sensitivity
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation MeasureTheory
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family}
  {w w' v v' u u' y ξ η : X} {g : Chart} {z z' : Contact}
  {T S t s c b σ r δ d K L A C M E a ε : ℝ} {n j k : ℕ}
  {f f' U V Z : ℝ → X} {G : ℝ → X →L[ℝ] X} {D : LagBall ip}
  {ι : Type} {l : Filter ι}
variable {W : Domain ip B m}

lemma ball_member (hh : 1 ≤ p.h) (hr : B.δ < W.radius) {x : Input} (hx : x ∈ ball p B) :
    Member W (down p x.2) :=
  ⟨(avg_down hh x.2).trans hx.1,(down_distance hh _ _).trans_lt (hx.2.2.trans_lt hr)⟩

theorem ball_response {θ : ℝ} {I : Leakage.Branch} (H : Setup ip B m E b θ I)
    (hr : B.δ < W.radius) {x : ι → Input} {x₀ : Input}
    (hi : ∀ i, x i ∈ ball p B) (h₀ : x₀ ∈ ball p B)
    (hx : Tendsto x l (𝓝 x₀)) {v : ι → X} (hv : Tendsto v l (𝓝 y)) :
    Tendsto (fun i => derivative B m (down p (x i).2) (v i)) l
      (𝓝 (derivative B m (down p x₀.2) y)) := by
  obtain ⟨C,hc,hb⟩ := H.shapes 4
  have hd : Tendsto (fun i => down p (x i).2) l (𝓝 (down p x₀.2)) := by
    simp only [← downCLM_eq_down H.hh]
    exact ((downCLM p H.hh).continuous.tendsto _).comp ((continuous_snd.tendsto _).comp hx)
  exact response_limit (ball_member H.hh hr h₀) hd (fun i => ball_member H.hh hr (hi i))
    hc (hb 0 _ h₀).slow (Eventually.of_forall fun i => (hb 0 _ (hi i)).slow) hv

end FoldExit.Sensitivity
