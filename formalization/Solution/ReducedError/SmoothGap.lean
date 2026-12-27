module

public import Solution.ReducedError.ProjectedFields

public section

/-! # Higher norms of the elliptic difference from its ambient norm and slow datum -/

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

lemma Equilibrium.range (h : Equilibrium ip n a w y) (hR : Region ip R) :
    Range p R ip.R_inc 0 w y :=
  ⟨hR.cover,by rw [abs_zero]; exact hR.pos.le,h.fast.le,h.slow.le⟩

lemma shape_change (hR : Region ip R) (hA : 0 ≤ A) (j l : ℕ) :
    ∃ M ≥ (1:ℝ), ∀ {n : ℕ} {a a' C : ℝ} {w y w' y' : X},
      Equilibrium ip 0 a w y → Equilibrium ip n a' w' y' →
      Fields p (j+2*l) w y A → Fields p (j+2*l) w' y' A →
      1/q p n^l ≤ C → ‖w-w'‖ ≤ C → Sob p j (y-y') C →
      Fields p j (w-w') (y-y') (M*C) := by
  induction j with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro n a a' C w y w' y' h h' hu hv hC hw hy
    rw [one_mul]
    exact ⟨sob_zero.mpr hw,hy⟩
  | succ j ih =>
    obtain ⟨M,hm,hi⟩ := ih
    obtain ⟨L,hl,hb⟩ := source_change hR hA j l
    have := one_pos.trans_le hm
    have hm' : 1 ≤ M+L*M := hm.trans (le_add_of_nonneg_right (by positivity))
    refine ⟨M+L*M,hm',?_⟩
    intro n a a' C w y w' y' h h' hu hv hC hw hy
    have hu' := hu.drop (show j+2*l ≤ j+1+2*l by omega)
    have hv' := hv.drop (show j+2*l ≤ j+1+2*l by omega)
    have hd := hi h h' hu' hv' hC hw (hy.drop (Nat.le_succ _))
    have hf := hb (h.range hR) (h'.range hR) hu' hv'
      (hC.trans (le_mul_of_one_le_left hy.nn hm)) hd
    refine ⟨?_,hy.mono (le_mul_of_one_le_left hy.nn hm')⟩
    rw [add_mul,mul_assoc]
    exact (h.gain_sub h' hd.fast hf.fast).drop (Nat.le_succ _)

lemma shape_source (hR : Region ip R) (hA : 0 ≤ A) (j l : ℕ) :
    ∃ M > (0:ℝ), ∀ {n : ℕ} {a a' C : ℝ} {w y w' y' : X},
      Equilibrium ip 0 a w y → Equilibrium ip n a' w' y' →
      Fields p (j+2*l) w y A → Fields p (j+2*l) w' y' A →
      1/q p n^l ≤ C → ‖w-w'‖ ≤ C → Sob p j (y-y') C →
      Fields p j (FoldExit.F p 0 0 w y - FoldExit.F p n 0 w' y')
        (FoldExit.G p 0 0 w y - FoldExit.G p n 0 w' y') (M*C) := by
  obtain ⟨M,hm,hi⟩ := shape_change hR hA j l
  obtain ⟨L,hl,hb⟩ := source_change hR hA j l
  refine ⟨L*M,mul_pos hl (one_pos.trans_le hm),?_⟩
  intro n a a' C w y w' y' h h' hu hv hC hw hy
  rw [mul_assoc]
  exact hb (h.range hR) (h'.range hR) hu hv (hC.trans (le_mul_of_one_le_left hy.nn hm))
    (hi h h' hu hv hC hw hy)

end FoldExit.ReducedError
