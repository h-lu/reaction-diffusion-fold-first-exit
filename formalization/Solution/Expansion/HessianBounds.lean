module

public import Solution.Expansion.UniformSmallness

@[expose] public section

/-! # Scalar Hessian estimates on the closed reaction domain -/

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

structure Control (φ : Reaction) (δ K : ℝ) : Prop where
  smooth : regularOn φ δ
  pos : 0 < K
  size : ∀ z ∈ domain δ, |φ z| ≤ K
  lip : ∀ z ∈ domain δ, ∀ z' ∈ domain δ, |φ z - φ z'| ≤ K * ‖z-z'‖

lemma control_exists (hf : regularOn φ δ) : ∃ K, Control φ δ K := by
  have hc : ContinuousOn (fderiv ℝ φ) (domain δ) := fun z hz =>
    ((hf z hz).fderiv_right (by simp : (1:WithTop ℕ∞)+1 ≤ ∞)).continuousAt.continuousWithinAt
  obtain ⟨L,hl⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hc
  obtain ⟨K,hk,h⟩ := hf.bound
  refine ⟨max K L,hf,zero_lt_one.trans_le (hk.trans (le_max_left _ _)),
    fun z hz => (h z hz).trans (le_max_left _ _),?_⟩
  intro z hz z' hz'
  exact (convex_closedBall (0:State) δ).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (hf y hy).differentiableAt (by simp))
    (fun y hy => (hl y hy).trans (le_max_right _ _)) hz' hz

lemma Control.mono (H : Control φ δ K) (h : K ≤ L) : Control φ δ L :=
  ⟨H.smooth,H.pos.trans_le h,fun _ hz => (H.size _ hz).trans h,fun _ hz _ hz' =>
    (H.lip _ hz _ hz').trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))⟩

structure HessianControl (φ : Reaction) (δ K : ℝ) : Prop where
  smooth : regularOn φ δ
  pos : 0 < K
  vv : Control (hessian 0 φ) δ K
  uv : Control (hessian 1 φ) δ K
  uu : Control (hessian 2 φ) δ K

lemma hessian_control (hf : regularOn φ δ) : ∃ K, HessianControl φ δ K := by
  obtain ⟨a,h₁⟩ := control_exists (hessian_regular hf 0)
  obtain ⟨b,h₂⟩ := control_exists (hessian_regular hf 1)
  obtain ⟨c,h₃⟩ := control_exists (hessian_regular hf 2)
  exact ⟨max a (max b c),hf,h₁.pos.trans_le (le_max_left _ _),h₁.mono (le_max_left _ _),
    h₂.mono (le_max_of_le_right (le_max_left _ _)),
    h₃.mono (le_max_of_le_right (le_max_right _ _))⟩

def small (p : Model) (w : X) (a : ℝ) := ∀ x ∈ domK p, |value p w x| ≤ a

lemma Control.field (H : Control φ δ K) (hl : 0 < p.L) (hr : Range p δ C ε u v) :
    small p (react p φ ε u v) K := by
  intro x hx
  rw [react_value hl H.smooth hr hx]
  exact H.size _ (hr.inside hl x)

lemma Control.vanish (H : Control φ δ K) (hl : 0 < p.L) (hr : Range p δ C ε u v)
    (h₀ : ∀ x ∈ domK p, φ (value p u x,value p v x,0) = 0) :
    small p (react p φ ε u v) (K*|ε|) := by
  have hr' : Range p δ C 0 u v :=
    ⟨hr.cover,by rw [abs_zero]; exact (abs_nonneg _).trans hr.small,hr.fast,hr.slow⟩
  intro x hx
  rw [react_value hl H.smooth hr hx]
  have he := H.lip _ (hr.inside hl x) _ (hr'.inside hl x)
  simpa [arg,h₀ x hx,Prod.norm_def] using he

end FoldExit.Expansion
