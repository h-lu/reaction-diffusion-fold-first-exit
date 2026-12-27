module

public import Solution.Deep.CutWeights

@[expose] public section

/-! # Damping on the low range and boundedness on the complementary range -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Deep
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Packets
open FoldExit.Separation hiding mass
open FoldExit.Convolution FoldExit.LocalFlow FoldExit.Dual FoldExit.Leakage
open FoldExit.Tails MeasureTheory
variable {γ L A M T D : ℝ} {r₁ r₂ : Run} {u₀ v₀ : X} {U V f g₁ : ℝ → X}
  {P R Y Z : ℝ → ℝ} {J : Upper.Context h}
open FoldExit.Homogeneous
open FoldExit.Injection
variable {u' v' z z' ξ η : X} {u₁ v₁ : ℝ → X} {N₀ : ℕ} {τ : ℝ}
variable {D₀ : ℝ} {F₁ G₁ F₂ G₂ : ℝ → ℝ} {a₁ b₁ : ℝ → X} {y₀ : X}
open FoldExit.Impulse

def jointBound (p : Model) (n k : ℕ) (u : X) (A : ℝ) :=
  lo n u ≤ A ∧ hi p n k u ≤ A

lemma jointBound.strong (h : ‖u‖ ≤ A) : jointBound p n k u A :=
  ⟨(lo_strong _ _).trans h,(hi_strong _ _ _ _).trans h⟩

lemma jointBound.weak (hn : 0 < n) (h : ‖lower p k u‖ ≤ A) :
    jointBound p n k u (scale p n k * A) :=
  ⟨(lo_weak p hn k u).trans (mul_le_mul_of_nonneg_left h (scale_pos _ _ _).le),
    (hi_weak _ _ _ _).trans (mul_le_mul_of_nonneg_left h (scale_pos _ _ _).le)⟩

lemma jointBound.add (ha : jointBound p n k u A) (hb : jointBound p n k v C) :
    jointBound p n k (u+v) (A+C) := by
  constructor
  · rw [lo,← projCLM_eq_proj,map_add,projCLM_eq_proj,projCLM_eq_proj]
    exact (norm_add_le _ _).trans (add_le_add ha.1 hb.1)
  have he : high n (u+v) = high n u + high n v := by
    simp only [high,← projCLM_eq_proj,map_add]; abel
  rw [hi,he,map_add]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (scale_pos p n k).le)
  rw [mul_add]
  exact add_le_add ha.2 hb.2

lemma jointBound.mono (ha : jointBound p n k u A) (hb : A ≤ C) : jointBound p n k u C :=
  ⟨ha.1.trans hb,ha.2.trans hb⟩

def admissibleFactor (p : Model) (k : ℕ) (γ L : ℝ) (w : X) :=
  controls p 0 w (γ/2) ∧ controls p k w L

lemma split_drift (hl : 0 < p.L) (hn : 0 < n) (hw : admissibleFactor p k γ L w) (u : X) :
    jointBound p n k (mulX p w u) (γ/2 * lo n u + L * hi p n k u) := by
  have he : mulX p w u = specMul p w (proj n u) + specMul p w (high n u) := by
    simp only [← Dual.mul_eq hl,← mulXCLM_apply p hl,← map_add,high,add_sub_cancel]
  rw [he]
  have hf := hw.1.apply hl (by decide : 0 ≤ 0+2) (proj n u)
  rw [lower_zero,lower_zero] at hf
  have hg := jointBound.weak hn (hw.2.apply hl (show k ≤ k+2 by omega) (high n u))
  rw [mul_left_comm] at hg
  exact (jointBound.strong hf).add hg

lemma low_cont (h : ContinuousOn U (Icc 0 T)) (n : ℕ) :
    Majorant T (fun t => lo n (U t)) := by
  simpa only [lo,Function.comp_def,projCLM_eq_proj] using
    (show Majorant T (fun t => ‖projCLM n (U t)‖) from
      ⟨((projCLM n).continuous.comp_continuousOn h).norm,fun _ _ => norm_nonneg _⟩)

lemma high_cont (h : ContinuousOn U (Icc 0 T)) (p : Model) (n k : ℕ) :
    Majorant T (fun t => hi p n k (U t)) := by
  have hh : ContinuousOn (fun t => high n (U t)) (Icc 0 T) := by
    simp only [high,← projCLM_eq_proj]; exact h.sub ((projCLM n).continuous.comp_continuousOn h)
  exact (majorant_norm hh p k).left (scale_pos _ _ _).le

end FoldExit.Deep
