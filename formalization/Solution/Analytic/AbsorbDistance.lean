module

public import Solution.Analytic.DistanceBound

public section

/-! # Selecting the small branch using the existing algebraic convergence -/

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
  {A C M K b R E θ t s T L c r δ σ d D ε a : ℝ} {x : Input} {z z' : Contact}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
variable {Y Y' W : ℝ × X} {F₀ : ℝ × X → ℝ} {ρ : ℝ}

lemma distance_small (h : Setup ip B m E b θ I) (hi : I.idx = none) (hd : 0 < d) :
    ∀ᶠ n in atTop, ∀ x ∈ ball p B, LocalFlow.tiny p B.b b x →
      distanceAt ip.rp.fc n (contact p n m x) (contact p 0 m x) ≤ d := by
  obtain ⟨C,hc,hb⟩ := bounded_clocks h.H h.smooth 2
  obtain ⟨K,hK,hu⟩ := h.data 0 1
  obtain ⟨N,hN,hq⟩ := Wave.mu_large ip.rp.fc.fb.hL (K/d)
  filter_upwards [Leakage.large_eventually ip.rp.fc.fb.hL,eventually_ge_atTop N] with n hn hn'
  intro x hx ht
  have hh := hu hn hc.le (hb n (hN.trans_le hn')) x ⟨mem_univ _,hx⟩ ht
  have hs : K*Recovery.amplitude p n 1 0 I C ≤ d := by
    rw [Recovery.amplitude,Leakage.entryRate_affine hi,zero_div,mul_zero,zero_add,pow_one,
      ← mul_div_assoc,mul_one,div_le_iff₀ (q_pos p n),mul_comm d,← div_le_iff₀ hd]
    exact (hq n hn').trans (by unfold q; linarith)
  apply (distance_le (le_trans (abs_sub_comm _ _).le hh.time) hh.slow.norm
    (le_trans (abs_sub_comm _ _).le hh.mean)).trans
  rw [max_self,max_self]
  exact hs

lemma absorb_square (hk : 0 < K) (hd : 0 ≤ D) (hs : D ≤ 1/(2*K)) (he : D ≤ K*(ε+D^2)) :
    D ≤ 2*K*ε := by
  have hh := (le_div_iff₀ (by positivity : 0 < 2*K)).mp hs
  linarith only [he,mul_le_mul_of_nonneg_right hh hd]

end FoldExit.Analytic
