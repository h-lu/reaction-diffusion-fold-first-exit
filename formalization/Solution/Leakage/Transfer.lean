module

public import Solution.Convolution.SourceMajorant

@[expose] public section

/-! # Transfer of an omitted mode into the retained equation -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Leakage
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

def weight (p : Model) (n k : ℕ) := 1/q p n^(k+1)

lemma weight_pos (p : Model) (n k : ℕ) : 0 < weight p n k :=
  one_div_pos.mpr (pow_pos (q_pos p n) _)

def sends (p : Model) (n k : ℕ) (w : X) (A B : ℝ) :=
  ∀ {y : X} {C : ℝ}, Sob p k (high n y) C → ∀ τ ≥ (0:ℝ),
    weak p k (heat p τ (proj n (specMul p w (high n y)))) ≤
      (A+Real.exp (-μ p (n/2)*τ)*B)*(weight p n k*C)

lemma sends.mono (h : sends p n k w A₁ B₁) (ha : A₁ ≤ A₂) (hb : B₁ ≤ B₂) :
    sends p n k w A₂ B₂ := by
  intro y C hy τ hτ
  exact (h hy τ hτ).trans (mul_le_mul_of_nonneg_right
    (add_le_add ha (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le))
    (mul_nonneg (weight_pos _ _ _).le hy.nn))

lemma cancel_flat (hL : 0 < p.L) (n : ℕ) (w y : X) (a : ℝ) :
    proj n (specMul p w (high n y)) = proj n (specMul p (w-flat a) (high n y)) := by
  have he : specMul p (w-flat a) (high n y) = specMul p w (high n y) - a • high n y := by
    apply values_ext hL
    intro x _
    rw [value_specMul hL,value_subtract hL,value_subtract hL,value_specMul hL,
      value_smul,Spectral.value_flat,sub_mul]
  have hz : projCLM n (high n y) = 0 := by
    rw [high,map_sub,projCLM_eq_proj,projCLM_eq_proj,proj_idem,sub_self]
  rw [he,← projCLM_eq_proj,← projCLM_eq_proj,map_sub,map_smul,hz,smul_zero,sub_zero]

lemma direct (hL : 0 < p.L) (h : controls p k w A) (n : ℕ) : sends p n k w A 0 := by
  intro y C hy τ hτ
  rw [mul_zero,add_zero]
  refine (weak_heat p k hτ _).trans ((weak_proj _ _ _ _).trans ?_)
  obtain ⟨L,hl,hc⟩ := h
  apply (weak_product hL hl _).trans
  have h₁ := mul_le_mul_of_nonneg_right (cost_le p (le_refl k)) hl.nn
  exact mul_le_mul (h₁.trans hc) (weak_high hy) (weak_nonneg _ _ _)
    ((mul_nonneg (cost_pos _ _).le hl.nn).trans hc)

lemma constant (hL : 0 < p.L) (h : controls p k (w-flat a) A) (n : ℕ) :
    sends p n k w A 0 := by
  intro y C hy τ hτ
  rw [cancel_flat hL _ _ _ a]
  exact direct hL h n hy τ hτ

lemma separated (hL : 0 < p.L) (hn : 2 ≤ n) (h : controls p k w B₁)
    (ht : controls p k (high (n/2) w) A₁) : sends p n k w A₁ B₁ := by
  intro y C hy τ hτ
  rw [heat_proj_comm _ _ hτ]
  obtain ⟨a,ha,ha'⟩ := ht
  obtain ⟨b,hb,hb'⟩ := h
  apply (weak_proj _ _ _ _).trans
  apply (weak_hot_product hL hn hτ hb ha hy).trans
  rw [mul_add]
  have hs (c : ℝ) (hc : 0 ≤ c) := mul_le_mul_of_nonneg_right (cost_le p (le_refl k)) hc
  rw [mul_left_comm _ (Real.exp _)]
  exact mul_le_mul_of_nonneg_right (add_le_add ((hs _ ha.nn).trans ha')
      (mul_le_mul_of_nonneg_left ((hs _ hb.nn).trans hb') (Real.exp_pos _).le))
    (mul_nonneg (weight_pos _ _ _).le hy.nn)

end FoldExit.Leakage
