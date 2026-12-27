module

public import Solution.Tails.CompactSource

@[expose] public section

/-! # The two time scales with arbitrarily small prefactors on compact sets -/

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
variable {φ : Reaction} {w' y' : X} {e' : ℝ}
variable {U : Set Input} {δ : ℝ}

lemma four_mono (h : FourTails p N n k r e s C) (hh : C ≤ A) : FourTails p N n k r e s A :=
  ⟨h.fast.mono hh,h.slow.mono hh,h.F.mono hh,h.G.mono hh⟩

lemma four_interpolation (hδ : 0 < δ) (hc : 0 < C) (ht : 0 ≤ θ)
    (h₁ : FourTails p N n k r e s (δ^2/C))
    (h₂ : FourTails p N n k r e s (C*decay p N (l+l) θ)) :
    FourTails p N n k r e s (δ*decay p N l θ) := by
  rcases le_total δ (C*decay p N l θ) with h|h
  · refine four_mono h₁ ((div_le_iff₀ hc).mpr ?_)
    rw [sq,mul_assoc,mul_comm _ C]
    exact mul_le_mul_of_nonneg_left h hδ.le
  refine four_mono h₂ ?_
  rw [decay,pow_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (decay_pos _ _ _ ht).le

structure Decayed (p : Model) (N n k l : ℕ) (r : Run) (e t C : ℝ) : Prop where
  fast : Sob p k (high N (r.u t)) (C*fastWeight p N l e t)
  all : FourTails p N n k r e t (C*decay p N l (e*t))

def tailEstimate (p : Model) (B : Box) (m : Family) (E : ℝ) (U : Set Input) (k l N : ℕ) (C : ℝ) :=
  ∀ n, ∀ x ∈ U ∩ ball p B, ∀ e ∈ Ioo 0 E, let r := m.run n e x
    ∀ t ∈ Icc 0 r.t, Decayed p N n k l r e t C

lemma bounded_clocks (H : IncomingBox ip B m E D S J q₀) (h : smoothBounds p B m E k)
    (l : ℕ) : ∃ C > (0:ℝ), ∀ N > 0, tailEstimate p B m E univ k l N C := by
  obtain ⟨C,hc,hs,hf⟩ := two_clocks H h l
  refine ⟨C,hc,?_⟩
  intro N hN n x hx e he r t ht
  exact ⟨hf n x hx.2 e he t ht N hN,
    hs n x hx.2 e he t ht t (right_mem_Icc.mpr (half_le_self ht.1)) N⟩

theorem compact_clocks (H : IncomingBox ip B m E D S J q₀) (hR : Region ip R)
    (heR : E ≤ R) (hh : 1 ≤ p.h) (h : smoothBounds p B m E (p.h-1)) (hc : IsCompact U)
    (l : ℕ) (hδ : 0 < δ) : ∀ᶠ N in atTop, tailEstimate p B m E U (p.h-1) l N δ := by
  obtain ⟨C,hC,hb⟩ := slow_decay H h (l+l)
  have hh' := compact_four H hR heR h (compact_fields H hh h hc)
  filter_upwards [eventually_gt_atTop 0,hh' (δ^2/C) (by positivity)] with N hN h₁
  intro n x hx e he r t ht
  have hy := H.entry n x hx.2 e he
  have h₂ (s : ℝ) (hs : s ∈ Icc (t/2) t) :=
    four_interpolation hδ hC (slow_time hy ht).1
      (h₁ n x hx e he s ⟨(div_nonneg ht.1 two_pos.le).trans hs.1,hs.2.trans ht.2⟩)
      (hb n x hx.2 e he t ht s hs N)
  exact ⟨fast_tails hy hN ht h₂,h₂ t (right_mem_Icc.mpr (half_le_self ht.1))⟩

end FoldExit.Tails
