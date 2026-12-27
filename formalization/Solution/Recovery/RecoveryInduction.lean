module

public import Solution.Recovery.InteriorGain

@[expose] public section

/-! # Uniform recovery from negative regularity by repeated heat gains -/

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

def gainCost (K γ L τ : ℝ) := 1 + 2*K*(diffusionFactor τ + 3*(2*γ+2*L))

lemma gainCost_ge (hK : Gain K) (hγ : 0 < γ) (hL : 0 ≤ L) (hτ : 0 < τ) :
    1 ≤ gainCost K γ L τ := by
  have := hK.1
  unfold gainCost diffusionFactor
  exact le_add_of_nonneg_right (by positivity)

lemma Controlled.step (h : Controlled p n k e T γ L I r r') (hj : j+1 ≤ k+2)
    (hK : Gain K) (hs : 0 ≤ s) (ht : t ≤ T) (hτ : τ ∈ Ioc (0:ℝ) 1)
    (hdt : τ ≤ e*(t-s)) (hA : 0 ≤ A)
    (hb : ∀ x ∈ Icc s T, omittedSize n r' x ≤ A ∧ errSize p n (j+1) r r' x ≤ A) :
    errSize p n j r r' t ≤ gainCost K γ L τ*A := by
  have hγ := h.stable.shift
  have hl := h.stable.lip
  have hm : 0 ≤ (2*γ+2*L)*A := by positivity
  have hy x (hx : x ∈ Icc s T) :=
    h.both hj ⟨hs.trans hx.1,hx.2⟩ (hb x hx).1 (hb x hx).2
  have hf := h.stable.diff
  have hu := interior_lower (A:=A) (j:=j) hK hf.pos h.one hs ht hτ hdt hm hf.fast
    hf.contF (fun x hx => (hy x hx).1)
  have hv := interior_lower (A:=A) (j:=j) hK hf.pos le_rfl hs ht hτ hdt hm hf.slow
    hf.contG (fun x hx => (hy x hx).2)
  refine (add_le_add hu hv).trans ?_
  unfold gainCost
  linarith only [hA]

theorem recover_indices (hγ : 0 < γ) (hl : 0 ≤ L) (j : ℕ) (hτ : τ ∈ Ioc (0:ℝ) 1) :
    ∃ M > 0, ∀ {p : Model} {n k : ℕ} {e T s t A : ℝ} {I : Branch} {r r' : Run},
      Controlled p n k e T γ L I r r' → j ≤ k+2 → 0 ≤ s → t ∈ Icc s T → τ ≤ e*(t-s) →
      0 ≤ A → (∀ x ∈ Icc s T, omittedSize n r' x ≤ A ∧ errSize p n j r r' x ≤ A) →
      errSize p n 0 r r' t ≤ M*A := by
  induction j generalizing τ with
  | zero =>
    refine ⟨1,one_pos,?_⟩
    intro p n k e T s t A I r r' _ _ _ ht _ _ hb
    rw [one_mul]
    exact (hb t ht).2
  | succ j ih =>
    have hτ' : τ/2 ∈ Ioc (0:ℝ) 1 := ⟨half_pos hτ.1,(half_le_self hτ.1.le).trans hτ.2⟩
    obtain ⟨M,hm,hi⟩ := ih hτ'
    obtain ⟨K,hK⟩ := gain_exists
    have hc := gainCost_ge hK hγ hl hτ'.1
    refine ⟨M*gainCost K γ L (τ/2),mul_pos hm (one_pos.trans_le hc),?_⟩
    intro p n k e T s t A I r r' h hj hs ht hdt hA hb
    have he := h.stable.diff.pos
    let b := s+τ/2/e
    have hsb : s ≤ b := le_add_of_nonneg_right (div_pos hτ'.1 he).le
    have heq : e*(b-s) = τ/2 := by unfold b; rw [add_sub_cancel_left,mul_div_cancel₀ _ he.ne']
    have hdt' : τ/2 ≤ e*(t-b) := by linarith only [hdt,heq]
    have hbt := sub_nonneg.mp (nonneg_of_mul_nonneg_right (hτ'.1.le.trans hdt') he)
    rw [mul_assoc]
    refine hi h (Nat.le_of_succ_le hj) (hs.trans hsb) ⟨hbt,ht.2⟩ hdt'
      (mul_nonneg (zero_le_one.trans hc) hA) ?_
    intro x hx
    have hy := heq.symm.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub hx.1 (le_refl s)) he.le)
    exact ⟨(hb x ⟨hsb.trans hx.1,hx.2⟩).1.trans (le_mul_of_one_le_left hA hc),
      h.step hj hK hs hx.2 hτ' hy hA hb⟩

end FoldExit.Recovery
