module

public import Solution.Impulse.SourceLimit

@[expose] public section

/-! # The slow time primitive of the leading term -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Impulse
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Packets
open FoldExit.Separation hiding mass
open FoldExit.Convolution FoldExit.LocalFlow FoldExit.Dual FoldExit.Leakage
open FoldExit.Tails MeasureTheory
variable {γ L A M T D : ℝ} {r₁ r₂ : Run} {u₀ v₀ : X} {U V f g₁ : ℝ → X}
  {P R Y Z : ℝ → ℝ} {J : Upper.Context h}
open FoldExit.Homogeneous
open FoldExit.Injection
variable {u' v' z z' ξ η : X} {u₁ v₁ : ℝ → X} {N₀ : ℕ} {τ : ℝ}

def mainSource (p : Model) (m : Family) (x y : Input) (ε t : ℝ) :=
  leading p ((m.run 0 ε x).u t) (freeV p x y ε t)

def shape (p : Model) (m : Family) (x : Input) (τ : ℝ) (n : ℕ) (ε s : ℝ) :=
  weighted p n 1 s (background p m x τ n ε s)

def cumulative (p : Model) (m : Family) (x y : Input) (ε t : ℝ) :=
  ε • ∫ r in (0:ℝ)..t, lower p 2 (mainSource p m x y ε r)

lemma main_at (hl : 0 < p.L) (hh : 1 ≤ p.h) (he : 0 < ε) (hn : 0 < n)
    (ht : t ∈ Icc 0 (τ/ε)) :
    lower p 2 (mainSource p m x (addPair p false H n 1 α x) ε t) =
    (2*height p H n α^2) • shape p m x τ n ε (ε*μ p n*t) := by
  have hm := mu_pos hl hn
  have hs := mul_nonneg (mul_pos he hm).le ht.1
  have heq := pulse_square (H:=H) (j:=1) (α:=α) hl hh hn hs
  dsimp only at heq
  rw [show ε*μ p n*t/μ p n = ε*t by field_simp] at heq
  rw [mainSource,leading,freeV,(pair_initial hh).2,ite_eq_right Bool.false_ne_true,heq,shape,Packets.weighted,background,
    clock,mul_div_cancel_left₀ _ (mul_pos he hm).ne',min_eq_left ht.2,
    ← mulXCLM_apply p hl,map_smul,← QCLM_eq_Q,map_smul,map_smul,mulXCLM_apply,QCLM_eq_Q]

lemma cumulative_eq (hl : 0 < p.L) (hh : 1 ≤ p.h) (he : 0 < ε) (hn : 0 < n)
    (ht : t ∈ Icc 0 (τ/ε)) :
    cumulative p m x (addPair p false H n 1 α x) ε t = Separation.mass p H n α •
      ((2:ℕ) • ∫ s in (0:ℝ)..(ε*μ p n*t), shape p m x τ n ε s) := by
  have hm := mu_pos hl hn
  have heq (s : ℝ) (hs : s ∈ uIcc 0 t) :=
    main_at (m:=m) (x:=x) (H:=H) (α:=α) hl hh he hn
      (show s ∈ Icc 0 (τ/ε) by rw [uIcc_of_le ht.1] at hs; exact ⟨hs.1,hs.2.trans ht.2⟩)
  rw [cumulative,intervalIntegral.integral_congr heq,intervalIntegral.integral_smul,
    intervalIntegral.integral_comp_mul_left (shape p m x τ n ε) (mul_pos he hm).ne',mul_zero,
    two_smul ℕ,← two_smul ℝ,smul_smul,smul_smul,smul_smul,Separation.mass]
  congr 1
  field_simp

end FoldExit.Impulse
