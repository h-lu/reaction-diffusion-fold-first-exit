module

public import Solution.Recovery.PositiveRestart

@[expose] public section

/-! # Simultaneous comparison up to the restart time -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Recovery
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
open FoldExit.Tails
variable {γ α c d₀ : ℝ} {r' : Run}
open FoldExit.LocalFlow
variable {v₀ u₀ z₀ w₀ : X}
open FoldExit.Dual
variable {F G H U₁ V₁ F₁ G₁ : ℝ → ℝ} {σ τ η₀ : ℝ}
open FoldExit.Convolution
variable {P : ℝ × ℝ → Prop} {B₁ B₂ A₁ A₂ : ℝ}
variable {i₁ i₂ : Kind}
variable {I : Branch}
open FoldExit.Leakage

lemma spatial_lower (p : Model) (hj : j ≤ 1) (w : X) :
    spatial p j w = ‖lower p (1-j) w‖ := by
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · rw [Nat.sub_zero,lower_one,coefficients_norm]
  · rw [Nat.sub_self,lower_zero]
    simp [spatial]

lemma spatial_distance (p : Model) (hj : j ≤ 1) (r r' : Run) (n : ℕ) (t : ℝ) :
    Observation.together p j r r' t ≤ errSize p n (1-j) r r' t + excess p n (1-j) r' t := by
  rw [Observation.together,spatial_lower p hj,spatial_lower p hj,map_sub,map_sub,
    norm_sub_rev,norm_sub_rev (lower p (1-j) (r.v t)),← map_sub,← map_sub,
    split_u n, split_v n,map_add,map_add,errSize,excess,add_add_add_comm]
  exact add_le_add (norm_add_le _ _) (norm_add_le _ _)

lemma decayed_excess (hh : 1 ≤ p.h) (hj : j ≤ 1) (hc : 0 ≤ C) (he : 0 ≤ e) (ht : 0 ≤ t)
    (h : Decayed p n 0 (p.h-1) l r e t C) :
    excess p n (1-j) r t ≤ 2*C*tail p n j := by
  have hy := four_mono h.all (mul_le_of_le_one_right hc (decay_le p n l (mul_nonneg he ht)))
  have hu := spatial_tail hh hj hy.fast
  have hv := spatial_tail hh hj hy.slow
  rw [spatial_lower p hj] at hu hv
  exact (add_le_add hu hv).trans_eq (by ring)

lemma Controlled.sync (h : Controlled p n k e T γ L I r r') (hi : I.idx = some i)
    (hθ : Width γ L d₀ θ) (hT : e*T ≤ θ) (hj : j ≤ 1)
    (hc : 0 ≤ C) (hd : ∀ x ∈ Icc 0 T, excess p n (1-j) r' x ≤ C) (ht : t ∈ Icc 0 T) :
    Observation.together p j r r' t ≤ (supCost γ L * (2*L) + 1)*C := by
  have hs := h.system (show 1-j ≤ k+2 by omega) (left_mem_Icc.mpr h.stable.length) hc hd
  have hf : I.feedback e = 1 := by cases I <;> first | rfl | cases hi
  have hy := hs.weighted hθ (by rwa [sub_zero]) ht
  rw [h.stable.diff.fast.1,h.stable.diff.slow.1,map_zero,norm_zero,hf,one_mul,
    mul_zero,add_zero,zero_add] at hy
  refine (spatial_distance p hj r r' n t).trans ((add_le_add hy (hd t ht)).trans_eq ?_)
  ring

def syncCost (γ L : ℝ) := (supCost γ L * (2*L) + 1)*2

lemma syncCost_pos (hγ : 0 < γ) (hl : 0 ≤ L) : 0 < syncCost γ L := by
  have := supCost_pos hγ hl
  unfold syncCost
  positivity

theorem entrance_sync (W : Window ip B m E R A L d₀ I c d)
    (H : IncomingBox ip B m E D S J q₀) (hh : 1 ≤ p.h) (hi : I.idx = some i)
    (hθ : Width (dissipation p B.b) L d₀ θ) (hc : 0 ≤ C)
    (htail : tailEstimate p B m E U (p.h-1) 2 n C)
    (hx : x ∈ U ∩ ball p B) (hx' : tiny p B.b d₀ x)
    (he : e ∈ Ioo 0 E) (he' : e < d₀) (he₁ : e ≤ 1)
    (hj : j ≤ 1) (ht : t ∈ Icc 0 (θ/e)) :
    Observation.together p j (m.run n e x) (m.run 0 e x) t ≤
      syncCost (dissipation p B.b) L*C*tail p n j := by
  have hT := mul_div_cancel₀ θ he.1.ne'
  have hy := W.comparison H hx.2 hx' he he' he₁ (div_pos hθ.pos he.1).le
    (hT.trans_le hθ.window) n
  have hb (y : ℝ) (hs : y ∈ Icc 0 (θ/e)) := decayed_excess hh hj hc he.1.le hs.1
    (htail 0 x hx e he y ⟨hs.1,hs.2.trans (le_min_iff.mp hy.2.1).2⟩)
  have hp := Estimate.tail_pos p n j
  refine ((of_compared hy he₁).sync hi hθ hT.le hj (by positivity) hb ht).trans_eq ?_
  unfold syncCost
  ring

end FoldExit.Recovery
