module

public import Solution.Tails.DecayWeight

@[expose] public section

/-! # Tail estimates on the second half of any elapsed time interval -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Tails
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity MeasureTheory
variable {p : Model} {k i j n N : ℕ} {d s t T C L A K M R e : ℝ}
    {w y : X} {u v f g : ℝ → X}
variable {a : ℝ}
open FoldExit.Inner
variable {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
  {J : LagRates} {q₀ E : ℝ} {x : Input} {r : Run} {z : Contact} {m : Family}
open FoldExit.Smoothing
variable {l : ℕ} {b β θ : ℝ}

structure FourTails (p : Model) (N n k : ℕ) (r : Run) (e s C : ℝ) : Prop where
  fast : Sob p k (high N (r.u s)) C
  slow : Sob p k (high N (r.v s)) C
  F : Sob p k (high N (FoldExit.F p n e (r.u s) (r.v s))) C
  G : Sob p k (high N (FoldExit.G p n e (r.u s) (r.v s))) C

lemma four_tails (h₀ : FourBounds p n k r e s C) (ht : θ ∈ Icc (0:ℝ) 1)
    (h : 0 < θ → FourBounds p n (k+2*l) r e s (C*factor (θ/2)^(2*l))) (N : ℕ) :
    FourTails p N n k r e s ((C*4^l) * decay p N l θ) :=
  let hc := h₀.fields.fast.nn
  ⟨matching_tail hc h₀.fields.fast ht (fun hx => (h hx).fields.fast) N,
    matching_tail hc h₀.fields.slow ht (fun hx => (h hx).fields.slow) N,
    matching_tail hc h₀.sources.fast ht (fun hx => (h hx).sources.fast) N,
    matching_tail hc h₀.sources.slow ht (fun hx => (h hx).sources.slow) N⟩

lemma slow_time (h : Entry S J q₀ n e x z r) (ht : t ∈ Icc 0 r.t) : e*t ∈ Icc (0:ℝ) 1 := by
  have he := h.he.1.le
  have hh := (mul_le_mul_of_nonneg_left ht.2 he).trans h.stopped.time
  exact ⟨mul_nonneg he ht.1,by
    linarith only [hh,h.hb.2,ip.rp.hb_max_V,ip.rp.hV_red_le_half]⟩

def tailsOn (p : Model) (B : Box) (m : Family) (E : ℝ) (k l : ℕ) (C : ℝ) :=
  ∀ n, ∀ x ∈ ball p B, ∀ e ∈ Ioo 0 E, let r := m.run n e x
    ∀ t ∈ Icc 0 r.t, ∀ s ∈ Icc (t/2) t, ∀ N, FourTails p N n k r e s (C*decay p N l (e*t))

theorem slow_decay (H : IncomingBox ip B m E D S J q₀) (h : smoothBounds p B m E k)
    (l : ℕ) : ∃ C > (0:ℝ), tailsOn p B m E k l C := by
  obtain ⟨A,hA,h₀⟩ := h.1
  obtain ⟨M,_,h₁⟩ := h.2 (2*l)
  let C := max A M
  have hC : 0 < C := hA.trans_le (le_max_left _ _)
  refine ⟨C*4^l,by positivity,?_⟩
  intro n x hx e he r t ht s hs N
  have hs' : s ∈ Icc 0 r.t := ⟨(div_nonneg ht.1 two_pos.le).trans hs.1,hs.2.trans ht.2⟩
  have hθ := slow_time (H.entry n x hx e he) ht
  refine four_tails ((h₀ n x hx e he s hs').mono (le_max_left _ _)) hθ ?_ N
  intro hθ'
  have ha : e*t/2 ∈ Ioc (0:ℝ) 1 := ⟨half_pos hθ',(half_le_self hθ.1).trans hθ.2⟩
  have has : e*t/2 ≤ e*s := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hs.1 he.1.le
  exact (h₁ n x hx e he _ ha s hs' has).mono (mul_le_mul_of_nonneg_right
    (le_max_right _ _) (pow_nonneg (zero_le_one.trans (factor_one ha)) _))

end FoldExit.Tails
