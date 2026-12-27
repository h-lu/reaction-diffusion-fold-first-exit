module

public import Solution.Packets.PhysicalMode

@[expose] public section

/-! # Decomposition into the constant, difference and sum frequencies -/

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

def side (p : Model) (k : ℕ) := (Real.sqrt 2)⁻¹ • tone p k

lemma side_value (p : Model) (n : ℕ) (x : ℝ) :
    value p (side p n) x = mode p n x / Real.sqrt 2 := by
  rw [side,value_smul,tone_value,inv_mul_eq_div]

lemma pattern_split (p : Model) (j : ℕ) : pattern p j = flat 1 + side p j := by
  rw [side,tone,smul_smul,inv_mul_eq_div]
  rfl

lemma packet_product (hl : 0 < p.L) (hn : 0 < n) (hj : 0 < j) (a b c d : ℝ) :
    mulX p (packet p n j a b) (packet p n j c d) =
      (a*c+b*d) • flat 1 + (a*d+b*c) • side p j +
      (a*c) • side p (2*n) + (a*d+b*c) • side p (n+(n+j)) + (b*d) • side p (2*(n+j)) := by
  apply Tails.values_ext hl
  intro x hx
  rw [value_mulX hl _ _ hx,packet_value hl,packet_value hl]
  simp only [value_add hl,value_smul,Spectral.value_flat,side_value]
  have hn' : 0 < n+j := by omega
  have h1 := mode_mul p n n x
  have h2 := mode_mul p (n+j) (n+j) x
  have h3 := mode_mul p n (n+j) x
  simp only [hn.ne',hn'.ne',show n ≠ n+j by omega,show n ≤ n+j by omega,
    ite_true,ite_false,Nat.add_sub_cancel_left] at h1 h2 h3
  linear_combination a*c*h1 + b*d*h2 + (a*d+b*c)*h3

lemma side_decay (hl : 0 < p.L) :
    Tendsto (fun n => lower p 2 (side p n)) atTop (𝓝 0) := by
  simp only [side,map_smul]
  simpa using (tone_decay hl).const_smul (Real.sqrt 2)⁻¹

lemma side_le (p : Model) (n : ℕ) : ‖lower p 1 (side p n)‖ ≤ 1 := by
  rw [side,map_smul,lower_tone_one,norm_smul,axis_norm,mul_one,Real.norm_eq_abs,
    abs_inv,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by norm_num))

end FoldExit.Packets
