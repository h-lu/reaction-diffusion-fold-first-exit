module

public import Solution.SmoothInput.SmoothTrajectories

public section

/-! # Arbitrary powers of rank in both entry estimates -/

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
variable {U : Set X} {F : ℕ → X → ℝ → Exit}
variable {A : Airy} {D : ℕ → Input → Exit} {Y : ℝ} {r₁ r₂ : Run}
variable {H₀ : ℕ} {P : ℝ → Exit}
open FoldExit.Tails
variable {Z : Contact} {n₀ : ℕ}

lemma decay_lower (p : Model) (n k : ℕ) (ht : t ∈ Icc (0:ℝ) 1) :
    (q p n ^ k)⁻¹ ≤ decay p n k t := by
  rw [decay,inv_pow]
  have hm := mu_nonneg p n
  have ht₀ := ht.1
  apply inv_anti₀ (pow_pos (by positivity) _)
  exact pow_le_pow_left₀ (by positivity) (add_le_add le_rfl
    (mul_le_of_le_one_right hm ht.2)) _

lemma smooth_clocks (h : Setup ip B m E b θ I)
    (hx : x ∈ ball p B) (hu : regularData p x) (k l : ℕ) :
    ∃ C > (0:ℝ), ∀ N > 0, tailEstimate p B m E {x} k 2 N (C/q p N^l) := by
  obtain ⟨C,hc,hb⟩ := all_orders h hx hu k (l+2)
  refine ⟨C,hc,fun N hn n y hy ε he => ?_⟩
  obtain ⟨rfl,_⟩ := hy
  intro r t ht
  have hq := q_pos p N
  have hh := h.H.entry n y hx ε he
  have hd : C/q p N^(l+2) ≤ C/q p N^l*decay p N 2 (ε*t) := by
    rw [pow_add,← div_div,div_eq_mul_inv (C / _)]
    exact mul_le_mul_of_nonneg_left (decay_lower p N 2 (slow_time hh ht)) (by positivity)
  have hu' := fun s (hs : s ∈ Icc 0 t) =>
    four_mono (hb n ε he s ⟨hs.1,hs.2.trans ht.2⟩ N) hd
  exact ⟨fast_tails hh hn ht (fun s hs => hu' s ⟨(div_nonneg ht.1 (by norm_num : (0:ℝ) ≤ 2)).trans hs.1,hs.2⟩),
    hu' t (right_mem_Icc.mpr ht.1)⟩

lemma entry_bounded (p : Model) (I : Leakage.Branch) (n : ℕ) (he : ε ∈ Ioc (0:ℝ) 1) :
    Leakage.entryRate p n ε I ≤ 2 := by
  have h₁ : ε/q p n^(p.h+1) ≤ 1 :=
    div_le_one_of_le₀ (he.2.trans (one_le_pow₀ (q_ge_one _ _))) (by have := q_pos p n; positivity)
  unfold Leakage.entryRate
  split
  · unfold resolution rate
    have h₂ (j : ℕ) : 1/q p n^j ≤ 1 :=
      div_le_one_of_le₀ (one_le_pow₀ (q_ge_one _ _)) (by have := q_pos p n; positivity)
    exact (add_le_add (h₂ _) h₁).trans_eq (by norm_num)
  linarith

lemma smooth_amplitude (p : Model) (I : Leakage.Branch) (n l : ℕ) (hc : 0 < C)
    (he : ε ∈ Ioc (0:ℝ) 1) :
    Recovery.amplitude p n l ε I (C/q p n^l) ≤ (2*C+1)/q p n^l := by
  refine (add_le_add (mul_le_mul_of_nonneg_left (entry_bounded p I n he)
    (div_nonneg hc.le (pow_nonneg (q_pos _ _).le l))) le_rfl).trans_eq ?_
  ring

end FoldExit.SmoothInput
