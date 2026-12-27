module

public import Solution.Recovery.HighDifference

@[expose] public section

/-! # Positive Sobolev orders without rank-dependent interpolation losses -/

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

def nextCost (K τ L M C : ℝ) := K*(diffusionFactor τ*(M+C)+3*(L*M))+C

lemma raise_difference (h : Difference p n e T r r') (he₁ : e ≤ 1)
    (hK : Gain K) (hl : 0 < L) (hm : 0 < M) (ha : 0 ≤ A)
    (hs : 0 ≤ s) (ht : t ∈ Icc s T) (hτ : τ ∈ Ioc (0:ℝ) 1) (hdt : τ ≤ e*(t-s))
    (hb : ∀ x ∈ Icc s T, atDistance p j r r' x (M*A) ∧
      Fields p j (driftU p n e r r' x) (driftV p n e r r' x) (L*(M*A)) ∧
      Fields p (j+1) (high n (r'.u x)) (high n (r'.v x)) (C*A)) :
    atDistance p (j+1) r r' t (nextCost K τ L M C*A) := by
  have hu := interior_sob (A:=M*A+C*A) (j:=j) hK h.pos he₁ hs ht.2 hτ hdt
    (show 0 ≤ L*(M*A) by positivity) h.fast h.contF (fun x hx => by
      obtain ⟨h₁,h₂,h₃⟩ := hb x hx
      rw [one_mul]
      exact ⟨(retained_fields h₁ h₃).fast,h₂.fast⟩)
  have hv := interior_sob (A:=M*A+C*A) (j:=j) hK h.pos le_rfl hs ht.2 hτ hdt
    (show 0 ≤ L*(M*A) by positivity) h.slow h.contG (fun x hx => by
      obtain ⟨h₁,h₂,h₃⟩ := hb x hx
      have hv := sob_smul h₂.slow e
      rw [abs_of_pos h.pos] at hv
      exact ⟨(retained_fields h₁ h₃).slow,hv⟩)
  have hd := (hb t ht).2.2
  rw [show nextCost K τ L M C*A =
    K*(diffusionFactor τ*(M*A+C*A)+3*(L*(M*A)))+C*A by unfold nextCost; ring]
  unfold atDistance
  rw [split_u n,split_v n]
  exact ⟨sob_add hu hd.fast,sob_add hv hd.slow⟩

lemma positive_orders (H : IncomingBox ip B m E D S J q₀) (hR : Region ip R)
    (heR : E ≤ R) (hsm : smoothBounds p B m E k) (ha : a ∈ Ioc (0:ℝ) 1)
    (j l : ℕ) (hτ : τ ∈ Ioc (0:ℝ) 1) :
    ∃ M > (0:ℝ), ∀ n, ∀ x ∈ ball p B, ∀ e ∈ Ioo 0 E, e ≤ 1 →
      let r := m.run n e x
      let r' := m.run 0 e x
      ∀ s T A, 0 ≤ s → a ≤ e*s → T ≤ min r.t r'.t → 1/q p n^l ≤ A →
      (∀ y ∈ Icc s T, atDistance p 0 r r' y A) →
      ∀ t ∈ Icc s T, τ ≤ e*(t-s) → atDistance p j r r' t (M*A) := by
  induction j generalizing τ with
  | zero =>
    refine ⟨1,one_pos,?_⟩
    intro n x hx e he he₁ r r' s T A hs has hT ha hb t ht hdt
    rw [one_mul]
    exact hb t ht
  | succ j ih =>
    have hτ' : τ/2 ∈ Ioc (0:ℝ) 1 := ⟨half_pos hτ.1,(half_le_self hτ.1.le).trans hτ.2⟩
    obtain ⟨M,hm,hi⟩ := ih hτ'
    obtain ⟨L,hl,hdr⟩ := positive_lip H hR heR hsm ha j
    obtain ⟨C,hc,htail⟩ := positive_tail hsm ha (j+1) l
    obtain ⟨K,hK⟩ := gain_exists
    have := hK.1
    have := hτ'.1
    refine ⟨nextCost K (τ/2) L M C,by unfold nextCost diffusionFactor; positivity,?_⟩
    intro n x hx e he he₁ r r' s T A hs has hT hA hb t ht hdt
    have hA' : 0 ≤ A := (by have := q_pos p n; positivity : 0 ≤ 1/q p n^l).trans hA
    let b := s+τ/2/e
    have hsb : s ≤ b := le_add_of_nonneg_right (div_pos hτ'.1 he.1).le
    have heq : e*(b-s) = τ/2 := by unfold b; rw [add_sub_cancel_left,mul_div_cancel₀ _ he.1.ne']
    have hdt' : τ/2 ≤ e*(t-b) := by linarith only [hdt,heq]
    have hbt := sub_nonneg.mp (nonneg_of_mul_nonneg_right (hτ'.1.le.trans hdt') he.1)
    have h := retained (H.entry n x hx e he) (H.entry 0 x hx e he) hT
    refine raise_difference h he₁ hK hl hm hA' (hs.trans hsb) ⟨hbt,ht.2⟩ hτ' hdt' ?_
    intro y hy
    have hy' : y ∈ Icc s T := ⟨hsb.trans hy.1,hy.2⟩
    have hy₀ : 0 ≤ y := hs.trans hy'.1
    have hay := has.trans (mul_le_mul_of_nonneg_left hy'.1 he.1.le)
    have h₁ := hi n x hx e he he₁ s T A hs has hT hA hb y hy'
      (heq.symm.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub hy.1 (le_refl s)) he.1.le))
    have h₂ := hdr n x hx e he y ⟨hy₀,hy.2.trans hT⟩ hay (M*A) h₁
    have h₃ := htail n x hx e he y ⟨hy₀,hy.2.trans (le_min_iff.mp hT).2⟩ hay
    exact ⟨h₁,h₂,h₃.mono (by rw [← mul_one_div]; exact mul_le_mul_of_nonneg_left hA hc.le)⟩

end FoldExit.Recovery
