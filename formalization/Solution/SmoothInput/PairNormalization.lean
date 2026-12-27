module

public import Solution.SmoothInput.OrderShift

public section

/-! # The normalization is exact on a polynomial plus one pair -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.SmoothInput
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

lemma polynomial_projection (hh : 1 ≤ p.h) (hf : finiteInput (u,v)) :
    ∀ᶠ n in atTop, proj n (down p v) = down p v := by
  obtain ⟨k,hk⟩ := hf
  filter_upwards [eventually_ge_atTop k] with n hn
  ext i
  rw [proj_apply]
  split
  · rfl
  next hi =>
    have h' : v i = 0 := (hk i (hn.trans (le_of_not_gt (mt Or.inr hi)))).2
    rw [down_mode hh,h',mul_zero]

lemma pair_energy (hh : 1 ≤ p.h) (H n : ℕ) (α : ℝ) :
    spatial p 0 (down p (wave p H n 1 α)) ^ 2 = 2 * (height p H n α)^2 := by
  simp only [spatial,ite_true]
  rw [Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _),
    tsum_eq_sum (s:={n,n+1})]
  · rw [Finset.sum_pair (show n ≠ n+1 by omega)]
    simp [pair_coeff hh,two_mul]
  intro i hi
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
  simp [pair_coeff hh,hi.1,hi.2]

lemma pair_omega (hh : 1 ≤ p.h) (hf : finiteInput (u,v)) (H : ℕ) (α : ℝ) :
    ∀ᶠ n in atTop, FoldExit.omega p n (down p (v+wave p H n 1 α)) = mass p H n α := by
  filter_upwards [polynomial_projection hh hf,eventually_gt_atTop 0] with n hf' hn
  rw [FoldExit.omega,projected_wave hh hn,hf',← downCLM_eq_down hh,map_add,
    downCLM_eq_down,downCLM_eq_down,add_sub_cancel_left,pair_energy hh,mass,
    mul_div_mul_left _ _ two_ne_zero]

lemma continuous_omega (hh : 1 ≤ p.h) (n : ℕ) :
    Continuous (fun v => FoldExit.omega p n (down p v)) := by
  simp only [FoldExit.omega,← downCLM_eq_down hh,← projCLM_eq_proj]
  exact (((spatial_continuous p 0).comp ((downCLM p hh).continuous.sub
    ((projCLM n).continuous.comp (downCLM p hh).continuous))).pow 2).div_const _

end FoldExit.SmoothInput
