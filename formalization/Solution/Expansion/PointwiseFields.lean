module

public import Solution.Expansion.HessianBounds

@[expose] public section

/-! # Uniform Taylor coefficients and their variation along a field segment -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Expansion
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
open FoldExit.LocalFlow FoldExit.Tails FoldExit.Dual FoldExit.Leakage
open FoldExit.Span FoldExit.Shift FoldExit.Sensitivity FoldExit.Injection
open FoldExit.Deep FoldExit.Kick FoldExit.Kernel FoldExit.Convolution MeasureTheory
variable {p : Model} {B : Box} {m : Family} {x y : Input} {k n j d i : ℕ}
  {a t s c C K E b θ ε L A M T γ σ δ τ α : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {J : Upper.Context h} {W : Sensitivity.Domain ip B m} {r : Run}
  {u v w z u₀ v₀ : X} {U V f g : ℝ → X} {R S : ℝ → ℝ}
  {e l h₁ : ℕ → ℝ} {ys : ℕ → Input} {N : ℕ → ℕ} {fast : Bool}
  {F G : ℕ → ℝ → X} {a₁ b₁ : ℝ → ℝ → X →L[ℝ] X}
  {P₁ P₂ : ℕ → ℝ → X →L[ℝ] X}
variable {D : Trial p ε T w}
  {tr : ∀ i, Trial p (e i) (τ/e i) w}
variable {err : ℕ → ℝ → ℝ}
open FoldExit.Probe
open FoldExit.Separation hiding mass
variable {R₁ : Linearized W (down p x.2)}
variable {hl : 0 < p.L}
open FoldExit.Coupling FoldExit.FirstVariation FoldExit.SmoothInput
variable {φ : Reaction} {lam : Option ℝ} {r₀ : ℝ} {ts : ℕ → ℝ}
variable {φ₀ : ℕ → ℕ}
open FoldExit.Background
variable {ψ : Reaction} {Z : X →L[ℝ] X}
open FoldExit.Principal
variable {z₀ : ℝ × ℝ} {u' v' ξ η : X}
variable {w' : X} {c₀ : ℝ}

lemma mix_range (hr : Range p δ C ε u v) (hr' : Range p δ C ε u' v')
    (hs : s ∈ Icc (0:ℝ) 1) : Range p δ C ε (Tails.mix u u' s) (Tails.mix v v' s) := by
  simpa only [Tails.mix_self] using hr.mix hr' hs

lemma move (hl : 0 < p.L) (hu : small p (u'-u) a) (hs : s ∈ Icc (0:ℝ) 1)
    {x : ℝ} (hx : x ∈ domK p) : |value p (Tails.mix u u' s) x - value p u x| ≤ a := by
  have h : value p (Tails.mix u u' s) x - value p u x = s * value p (u'-u) x := by
    rw [Tails.mix,value_add hl,value_smul,value_smul,value_subtract hl]
    ring
  rw [h,abs_mul,abs_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (hu _ hx)

lemma Control.shift (H : Control φ δ K) (hl : 0 < p.L)
    (hr : Range p δ C ε u v) (hr' : Range p δ C ε u' v')
    (hu : small p (u'-u) a) (hv : small p (v'-v) a) (ha : 0 ≤ a)
    (hs : s ∈ Icc (0:ℝ) 1) :
    small p (react p φ ε (Tails.mix u u' s) (Tails.mix v v' s) - react p φ ε u v) (K*a) := by
  intro x hx
  have h₁ := mix_range hr hr' hs
  rw [value_subtract hl,react_value hl H.smooth h₁ hx,react_value hl H.smooth hr hx]
  refine (H.lip _ (h₁.inside hl x) _ (hr.inside hl x)).trans
    (mul_le_mul_of_nonneg_left ?_ H.pos.le)
  simp only [arg,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,Real.norm_eq_abs]
  exact max_le (move hl hu hs hx) (max_le (move hl hv hs hx) ha)

abbrev l2 (p : Model) (u : X) := ‖lower p 1 u‖

lemma small.mul (hw : small p w a) (hl : 0 < p.L) (ha : 0 ≤ a) (u : X) :
    l2 p (mulX p w u) ≤ a * l2 p u := by
  rw [l2,l2,lower_one,lower_one,coefficients_norm,coefficients_norm]
  apply energy_domination hl ha
  intro x hx
  rw [value_mulX hl _ _ hx,abs_mul]
  exact mul_le_mul_of_nonneg_right (hw x hx) (abs_nonneg _)

lemma small.triple (hw : small p w a) (hl : 0 < p.L) (ha : 0 ≤ a)
    (hu : l2 p u ≤ A) (hv : l2 p v ≤ C) :
    ‖lower p 2 (Expansion.triple p w u v)‖ ≤ cost p 0 * (a*A) * C := by
  have he : Expansion.triple p w u v = mulX p (mulX p w u) v := by
    apply values_ext hl
    intro x _
    simp only [Expansion.triple,Relaxation.value_product hl,mul_assoc]
  rw [he]
  have hm := (hw.mul hl ha u).trans (mul_le_mul_of_nonneg_left hu ha)
  have hc := cost_pos p 0
  exact (Impulse.product_two hl _ _).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hm hc.le) hv (norm_nonneg _)
      (mul_nonneg hc.le ((norm_nonneg _).trans hm)))

end FoldExit.Expansion
