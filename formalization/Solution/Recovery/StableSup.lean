module

public import Solution.Recovery.IntervalSystem

@[expose] public section

/-! # Uniform control with a possibly small feedback weight -/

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

def supCost (γ L : ℝ) := 3*coupling γ L+2

lemma supCost_pos (hγ : 0 < γ) (hl : 0 ≤ L) : 0 < supCost γ L := by
  unfold supCost coupling
  positivity

lemma max_fast_bound (h : System p n e γ L a s T A f g u v) (ht : t ∈ Icc s T)
    (hc : 0 ≤ C) (hv : ∀ x ∈ Icc s T, ‖v x‖ ≤ C) :
    a*‖u t‖ ≤ coupling γ L*(C+(a*‖u s‖+A)) := by
  have hγ := h.shift
  have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (half_pos hγ).le) (sub_nonneg.mpr ht.1))
  have hl := h.lip
  have hi := h.fast_bound hc hv ht
  have hb : ‖u t‖ ≤ 2/γ*(L*C+A) + 2*‖u s‖ := by
    linarith only [hi,norm_nonneg (u s),mul_le_of_le_one_left (norm_nonneg (u s)) he]
  have hh := mass_rearrange hγ hl ⟨h.a_pos.le,h.one⟩ hc h.nn (norm_nonneg _) hb
  apply hh.trans
  exact mul_le_mul_of_nonneg_left (by linarith only [mul_le_of_le_one_left h.nn h.one])
    (by unfold coupling; positivity)

lemma max_slow_bound (h : System p n e γ L a s T A f g u v) (ht : t ∈ Icc s T)
    (hs : e*(T-s) ≤ θ) (hc : 0 ≤ C) (hv : ∀ x ∈ Icc s T, a*‖u x‖ + ‖v x‖ ≤ C) :
    ‖v t‖ ≤ θ*(L*C+A) + ‖v s‖ := by
  rw [add_comm _ ‖v s‖]
  exact (h.slow_bound hv ht).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (sub_le_sub ht.2 (le_refl s)) h.pos.le).trans hs) (add_nonneg (mul_nonneg h.lip hc) h.nn)))

theorem System.weighted (h : System p n e γ L a s T A f g u v) (hθ : Width γ L d₀ θ)
    (hs : e*(T-s) ≤ θ) (ht : t ∈ Icc s T) :
    a*‖u t‖ + ‖v t‖ ≤ supCost γ L * (a*‖u s‖ + ‖v s‖ + 2*A) := by
  have hn := nonempty_Icc.mpr (ht.1.trans ht.2)
  obtain ⟨x,hx,hu⟩ := isCompact_Icc.exists_isMaxOn hn h.fast.2.1.norm
  obtain ⟨y,hy,hv⟩ := isCompact_Icc.exists_isMaxOn hn h.slow.2.1.norm
  have hf := max_fast_bound h hx (norm_nonneg (v y)) (fun _ hi => hv hi)
  have ha := h.a_pos.le
  have hm := add_nonneg (mul_nonneg ha (norm_nonneg (u x))) (norm_nonneg (v y))
  have hg := max_slow_bound h hy hs hm (fun _ hi =>
    add_le_add (mul_le_mul_of_nonneg_left (hu hi) ha) (hv hi))
  have hk : 0 ≤ coupling γ L := (by norm_num : (0:ℝ) ≤ 2).trans (coupling_ge h.shift h.lip)
  have hb := close_mass ⟨hθ.pos.le,hθ.one⟩ h.lip hk hθ.absorb (norm_nonneg _)
    (add_nonneg (mul_nonneg ha (norm_nonneg _)) h.nn) h.nn (norm_nonneg _) hf hg
  have he : a*‖u s‖ + A + A + ‖v s‖ = a*‖u s‖ + ‖v s‖ + 2*A := by ring
  rw [he] at hb
  exact (add_le_add (mul_le_mul_of_nonneg_left (hu ht) ha) (hv ht)).trans hb

end FoldExit.Recovery
