module

public import Solution.Analytic.AnalyticWindow

@[expose] public section

/-! # Exponential contact comparison on a common subball -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Analytic
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E θ t s T L c r δ σ d D ε a : ℝ} {x : Input}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
variable {Y Y' W : ℝ × X} {F₀ : ℝ × X → ℝ} {ρ : ℝ}
open FoldExit.CoeffError

structure Test (h : Setup ip B m E b θ I) (N : ℕ) where
  n : ℕ
  x : Input
  large : N ≤ n
  member : x ∈ ball p B
  near : LocalFlow.tiny p B.b b x

abbrev Test.z (i : Test h N) := contact p i.n m i.x
abbrev Test.z' (i : Test h N) := contact p 0 m i.x
abbrev Test.scale (i : Test h N) := decay (exponent p B) i.n

lemma Test.pos (i : Test h N) : 0 < i.scale := decay_pos _ _

lemma Window.distance (W : Window h) :
    ∃ (N : ℕ) (K : ℝ), 0 < K ∧ ∀ i : Test h N,
      distanceAt ip.rp.fc i.n i.z i.z' ≤ K*i.scale := by
  obtain ⟨L,hL,hg⟩ := W.jets
  obtain ⟨K,hK,hk⟩ := quadratic_distance ip.rp.fc h.H.hb.1 hL
  obtain ⟨N,hN⟩ := eventually_atTop.1 (distance_small h W.affine
    (by positivity : 0 < 1/(2*K)))
  refine ⟨N,2*K,by positivity,?_⟩
  intro i
  refine absorb_square hK (distance_nn _ _ _ _) (hN i.n i.large i.x i.member i.near)
    (hk i.pos.le (Inner.contact_point W.ctx.box.layer h.hh i.n i.member).1
      (Inner.contact_point W.ctx.box.layer h.hh 0 i.member).1
      (sample_positive h W.ctx.box.path i.n i.member).2 (hg i.n i.x i.member)
      (W.speed i.n i.member) ?_)
  exact ((W.heat i.n i.member).remainders (W.heat 0 i.member)
    ip.rp.fc.fb.hL h.H.hb.1 (W.entrance i.member).1).1

lemma Test.increments (i : Test h N)
    (hd : distanceAt ip.rp.fc i.n i.z i.z' ≤ K*i.scale) :
    |i.z.T-i.z'.T| ≤ K*i.scale ∧
      ‖SmoothGraph.base ip.rp.fc i.n i.z-SmoothGraph.base ip.rp.fc 0 i.z'‖ ≤ K*i.scale ∧
      ‖i.z.v-i.z'.v‖ ≤ K*i.scale := by
  rw [distanceAt,abs_sub_comm,norm_sub_rev,max_le_iff] at hd
  refine ⟨hd.1,hd.2,?_⟩
  have hs := hd.2
  rw [Prod.norm_def] at hs
  exact (max_le_iff.mp hs).2

end FoldExit.Analytic
