module

public import Solution.Packets.PacketHeat

@[expose] public section

/-! # The normalized quadratic pulse in X⁻¹ and in L² -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Packets
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Sensitivity FoldExit.Sampling FoldExit.Separation
variable {W : Domain ip B m} {J : Upper.Context h} {lam : Option ℝ} {hl : 0 < p.L}
  {z z' : ℕ → X} {uₙ : ℕ → X} {T M E' σ : ℝ} {R : ℕ → X → ℝ → Exit}
open FoldExit.SmoothInput
variable {D₁ : Box} {τ : ℕ → ℝ}
open FoldExit.Homogeneous FoldExit.Dual
variable {A D L : ℝ} {f f' : ℝ → X} {ι : Type} {l₀ : Filter ι}

def square (p : Model) (n j : ℕ) (s : ℝ) :=
  (2:ℝ)⁻¹ • mulX p (pulse p n j s) (pulse p n j s)

lemma square_limit (hl : 0 < p.L) (hj : 0 < j) (s : ℝ) :
    Tendsto (fun n => lower p 2 (square p n j s)) atTop
      (𝓝 (Real.exp (-2*s) • lower p 2 (pattern p j))) := by
  have ht := product_limit hl hj tendsto_id (tendsto_const_nhds (x := Real.exp (-s)))
    (drift_limit hl j s) (tendsto_const_nhds (x := Real.exp (-s))) (drift_limit hl j s)
  have h' := ht.const_smul (2:ℝ)⁻¹
  rw [smul_smul,show (2:ℝ)⁻¹ * (2*Real.exp (-s)*Real.exp (-s)) = Real.exp (-2*s) by
    rw [show -2*s = -s + -s by ring,Real.exp_add]; ring] at h'
  simp only [square,map_smul]
  exact h'

lemma square_bound (hl : 0 < p.L) (hn : 0 < n) (hj : 0 < j) (hs : 0 ≤ s) :
    ‖lower p 1 (square p n j s)‖ ≤ 4*Real.exp (-2*s) := by
  have h₁ := (abs_of_pos (Real.exp_pos (-s))).le
  have h₂ := drift_bound hl hn j hs
  rw [square,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left (product_bound hl hn hj h₁ h₂ h₁ h₂)
    (by norm_num : 0 ≤ (2:ℝ)⁻¹)).trans_eq ?_
  rw [show -2*s = -s + -s by ring,Real.exp_add]
  ring

lemma pulse_square (hl : 0 < p.L) (hh : 1 ≤ p.h) (hn : 0 < n) (hs : 0 ≤ s) :
    let U := heat p (s / μ p n) (down p (wave p H n j α))
    mulX p U U = (2 * (height p H n α)^2) • square p n j s := by
  dsimp only
  rw [heat_pulse hl hh hn hs,square,smul_smul,show 2 * height p H n α ^ 2 * (2:ℝ)⁻¹ =
    height p H n α * height p H n α by ring]
  apply Tails.values_ext hl
  intro x hx
  rw [value_mulX hl _ _ hx,value_smul,value_smul,value_mulX hl _ _ hx]
  ring

lemma pulse_continuous (p : Model) (n j : ℕ) : Continuous (pulse p n j) := by
  unfold pulse packet driftRate
  fun_prop

lemma square_continuous (hl : 0 < p.L) (n j : ℕ) : Continuous (square p n j) := by
  have ht := pulse_continuous p n j
  unfold square
  simp_rw [← mulXCLM_apply p hl]
  fun_prop

end FoldExit.Packets
