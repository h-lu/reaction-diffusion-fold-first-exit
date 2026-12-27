module

public import Solution.ReducedError.StaticPoint

@[expose] public section

/-! # Smooth shape and source tails from the stationary equation -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.ReducedError
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity MeasureTheory
variable {p : Model} {k i j n N : ℕ} {d s t T C L A K M R e : ℝ}
    {w y : X} {u v f g : ℝ → X}
variable {a : ℝ}
open FoldExit.Inner hiding amplitude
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
open FoldExit.Recovery
variable {z' : Contact} {g₀ : Chart}
variable {gp : GraphParams p} {fc : FoldChartParams p} {n' : ℕ} {a' : ℝ}

lemma smooth_shape (hR : Region ip R) (hA : 0 ≤ A) (j : ℕ) :
    ∃ C > (0:ℝ), ∀ {n : ℕ} {a : ℝ} {w y : X}, Equilibrium ip n a w y →
      Sob p j y A → Sob p j w C := by
  induction j with
  | zero =>
    exact ⟨ip.R_inc,ip.hR_inc_pos,fun h _ => sob_zero.mpr h.fast.le⟩
  | succ j ih =>
    obtain ⟨C,hc,hb⟩ := ih
    obtain ⟨M,hm,hf⟩ := tame_reaction ip.rp.fc.fb.hL hR.fast j ip.hR_inc_pos.le hR.cover
    have := one_pos.trans_le hm
    refine ⟨C+M*(1+(C+A)),by positivity,?_⟩
    intro n a w y h hy
    have hy' := hy.drop (Nat.le_succ _)
    have hw := hb h hy'
    have hz := hf (e:=0) (by rw [abs_zero]; exact hR.pos.le) h.fast.le h.slow.le
      (hw.mono (le_add_of_nonneg_right hA)) (hy'.mono (le_add_of_nonneg_left hc.le))
    exact (h.lift hw (sob_proj hz n)).drop (Nat.le_succ _)

lemma smooth_force (hR : Region ip R) (hA : 0 ≤ A) (j : ℕ) :
    ∃ C > (0:ℝ), ∀ {n : ℕ} {a : ℝ} {w y : X}, Equilibrium ip n a w y →
      Sob p j y A → Sob p j (react p p.f 0 w y) C := by
  obtain ⟨C,hc,hb⟩ := smooth_shape hR hA j
  obtain ⟨M,hm,hf⟩ := tame_reaction ip.rp.fc.fb.hL hR.fast j ip.hR_inc_pos.le hR.cover
  have := one_pos.trans_le hm
  refine ⟨M*(1+(C+A)),by positivity,?_⟩
  intro n a w y h hy
  exact hf (by rw [abs_zero]; exact hR.pos.le) h.fast.le h.slow.le
    ((hb h hy).mono (le_add_of_nonneg_right hA)) (hy.mono (le_add_of_nonneg_left hc.le))

def opposite (N n n' : ℕ) := n = N ∧ n' = 0 ∨ n = 0 ∧ n' = N

lemma opposite.swap (h : opposite N n n') : opposite N n' n := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩

lemma projection_error (h : opposite N n n') (w : X) :
    ‖proj n w - proj n' w‖ = ‖high N w‖ := by
  unfold high
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [proj_zero,norm_sub_rev]
  · rw [proj_zero]

theorem equilibrium_tail (hR : Region ip R) (hA : 0 ≤ A) (l : ℕ) :
    ∃ C > (0:ℝ), ∀ {N n n' : ℕ} {a : ℝ} {w y : X}, opposite N n n' →
      Equilibrium ip n a w y → Sob p (2*l) y A →
      ‖FoldExit.F p n 0 w y - FoldExit.F p n' 0 w y‖ ≤ C/q p N^l := by
  obtain ⟨C,hc,hb⟩ := smooth_force hR hA (0+2*l)
  refine ⟨C,hc,?_⟩
  intro N n n' a w y ho h hy
  rw [FoldExit.F,FoldExit.F,projection_error ho]
  exact (gain_tail (k:=0) (hb h (by rwa [zero_add])) N).norm

end FoldExit.ReducedError
