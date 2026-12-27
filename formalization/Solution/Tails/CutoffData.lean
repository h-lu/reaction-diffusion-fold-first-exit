module

public import Solution.Tails.ForcedCap

@[expose] public section

/-! # Uniform truncated regularity for all fast profiles -/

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

structure FastData (p : Model) (k : ℕ) (w : X) (t C : ℝ) : Prop where
  base : Sob p k w C
  tail : ∀ N > 0, Sob p k (high N w) (C*(Real.exp (-μ p N*t) + 1/μ p N))
  cap : 0 < t → ∀ N > 0, Sob p (k+4) (proj N w) (C*capCost p N t)

lemma fast_data (h : Entry S J q₀ n e x z r) (ht : t ∈ Icc 0 r.t)
    (hc : 0 < C) (hb : ∀ s ∈ Icc 0 t, FourBounds p n k r e s C) (hA : C ≤ A)
    (ha : 0 < t → ∀ N > 0, Sob p (k+4) (proj N (r.u t)) (A*capCost p N t)) :
    FastData p k (r.u t) t A := by
  have hu := (h.stopped.mild ht.2).1
  have hi := (hb _ (left_mem_Icc.mpr ht.1)).fields.fast
  rw [hu.1] at hi
  refine ⟨(hb _ (right_mem_Icc.mpr ht.1)).fields.fast.mono hA,?_,ha⟩
  intro N hn
  have hf := high_mild ip.rp.fc.fb.hL hn one_pos ht.1 hc.le hu (high_bound hi N)
    (fun s hs => by rw [one_mul]; exact high_bound (hb s hs).sources.fast N)
  rw [one_mul,sub_zero] at hf
  refine hf.mono ?_
  have hm := mu_pos ip.rp.fc.fb.hL hn
  apply le_trans _ (mul_le_mul_of_nonneg_right hA (by positivity))
  exact le_of_eq (by ring)

theorem cutoff_data (H : IncomingBox ip B m E D S J q₀) (h : smoothBounds p B m E k) :
    ∃ C > (0:ℝ), ∀ n, ∀ x ∈ ball p B, ∀ e ∈ Ioo 0 E, let r := m.run n e x
      ∀ t ∈ Icc 0 r.t, FastData p k (r.u t) t C := by
  obtain ⟨C,hc,hb⟩ := h.1
  obtain ⟨A,ha,hu⟩ := below_cutoff ip.rp.fc.fb.hL hc.le k
  refine ⟨max C A,hc.trans_le (le_max_left _ _),?_⟩
  intro n x hx e he r t ht
  have hy := H.entry n x hx e he
  have hw (s : ℝ) (hs : s ∈ Icc 0 t) := hb n x hx e he s ⟨hs.1,hs.2.trans ht.2⟩
  refine fast_data hy ht hc hw (le_max_left _ _) ?_
  intro hp N hn
  have hf := (hy.stopped.mild ht.2).1
  have hi := (hw _ (left_mem_Icc.mpr ht.1)).fields.fast
  rw [hf.1] at hi
  have hq := q_pos p N
  exact (hu hp hn hf hi (hw _ (right_mem_Icc.mpr ht.1)).fields.fast
    (fun s hs => (hw s hs).sources.fast)).mono
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by unfold capCost; positivity))

end FoldExit.Tails
