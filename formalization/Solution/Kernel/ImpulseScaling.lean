module

public import Solution.Kernel.HeatObserver

@[expose] public section

/-! # Changing from physical time to the scale of the concentrated sources -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Kernel
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Recovery MeasureTheory
variable {p : Model} {s t T a b c d L γ ε τ K C M r z : ℝ} {u v w : X}
  {U V W f g : ℝ → X} {A B D : ℝ → X →L[ℝ] X}
  {i j k : ℕ} {x y e h : ℕ → ℝ} {ξ η : ℕ → X} {α β : ℕ → ℝ → X →L[ℝ] X}
variable {F G : ℕ → ℝ → X} {a₁ b₁ : ℝ → ℝ → X →L[ℝ] X} {l : ℕ → ℝ}

def concentrate (ε a : ℝ) (f : ℝ → X) (t : ℝ) := (a/ε) • f (a*t)

lemma continuous_concentrate (hf : Continuous f) (ε a : ℝ) : Continuous (concentrate ε a f) :=
  (hf.comp (show Continuous (fun t => a*t) by fun_prop)).const_smul (a/ε)

lemma injected_smul (ha : Stable γ A) (p : Model) (B : ℝ → X →L[ℝ] X)
    (ht : s ≤ T) (c : ℝ) (u : X) :
    injected p A B s T (c • u) = c • injected p A B s T u := by
  rw [injected,injected,← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun t hi => ?_
  rw [uIcc_of_le ht] at hi
  simp only [applyAt,(ha.shift s).scale p u c (sub_nonneg.mpr hi.1),map_smul]

def mixed (p : Model) (A B : ℝ → X →L[ℝ] X) (ε a : ℝ) (f g : ℝ → X) (t : ℝ) :=
  concentrate ε a g t + B t (impulseFlow p A (concentrate ε a f) t)

lemma mixed_cont (ha : Stable γ A) (hb : Observer K B) (p : Model)
    (ε a : ℝ) (hf : Continuous f) (hg : Continuous g) : Continuous (mixed p A B ε a f g) :=
  (continuous_concentrate hg _ _).add (hb.apply continuous_id
    (ha.continuous_flow p (continuous_concentrate hf _ _)))

def sampled (p : Model) (A B : ℝ → X →L[ℝ] X) (ε a T : ℝ) (f g : ℝ → X) (r : ℝ) :=
  propagate p (ε*(T-r/a)) (g r) + injected p A (received p B ε T) (r/a) T (f r)

lemma sampled_cont (ha : Stable γ A) (hb : Observer K B) (p : Model)
    (ε a T : ℝ) (hf : Continuous f) (hg : Continuous g) (ha' : 0 < a) :
    Continuous (sampled p A B ε a T f g) := by
  have h₁ := continuous_injected ha (hb.received p ε T) p
    (hf.comp (show Continuous (fun t => a*t) by fun_prop)) T
  have h₂ := h₁.comp (continuous_id.div_const a)
  have h₃ : Continuous (fun r => ε*(T-r/a)) := by fun_prop
  have h₄ := (propagate_cont p).comp (h₃.prodMk hg)
  simpa only [Function.comp_def,id_eq,mul_div_cancel₀ _ ha'.ne',sampled]
    using! h₄.add h₂

end FoldExit.Kernel
