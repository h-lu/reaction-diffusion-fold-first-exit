module

public import Solution.Positive.OperatorUniform

@[expose] public section

/-! # Stability with a varying nonautonomous linear operator -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Positive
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
open FoldExit.Deep FoldExit.SmoothInput
variable {σ : ℝ} {X₁ X₂ : ℝ → X}
variable {ys : ℕ → Input} {tr : ∀ i : ℕ, Kick.Trial p (e i) (τ/e i) w}
open FoldExit.Kick FoldExit.Recovery
variable {R₀ : ℝ} {ψ : Reaction}
open FoldExit.Regularize
variable {z₁ z₂ : ℝ → X}
variable {seqU : ℕ → ℝ → X}
open FoldExit.Sensitivity
variable {W : Sensitivity.Domain ip B m}
variable {lam : Option ℝ} {hl : 0 < p.L}
open FoldExit.Relaxation
variable {d₁ d₂ T₀ T₁ d₀ : ℝ} {a₀ b₀ : Input} {r₀ : Run}
  {Y₁ Y₂ F₀ G₀ : ℝ → Input} {A₀ A₁ : ℝ → Input →L[ℝ] Input}
variable {E' : ℝ} {rs rs' : ℕ → Run} {xs : ℕ → Input}

structure Control (D : Variation hl a r₁ w) (M : ℝ) : Prop where
  one : 1 ≤ M
  path : ∀ s ∈ Icc 0 (r₁.t+1), ‖D.path s‖ ≤ M
  force : ∀ s ∈ Icc 0 (r₁.t+1), ‖D.forcing s‖ ≤ M
  op : ∀ s ∈ Icc 0 (r₁.t+1), ‖coefficient hl a r₁ s‖ ≤ M

lemma control_exists (D : Variation hl a r₁ w) (hr : 0 ≤ r₁.t)
    (hc : ContinuousOn (state r₁) (Icc 0 r₁.t)) : ∃ M, Control D M := by
  have hc' : ContinuousOn (stoppedState r₁) (Icc 0 (r₁.t+1)) :=
    (stopped_cont hr hc).mono Icc_subset_Ici_self
  have hd : ContinuousOn (coefficient hl a r₁) (Icc 0 (r₁.t+1)) := by
    unfold coefficient
    simpa only [Function.comp_def] using (op_continuous hl).comp_continuousOn
      ((continuousOn_const (c:=a)).prodMk (hc'.prodMk hc'))
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn D.solution.cont
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn D.solution.source
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
  refine ⟨max (max 1 M) (max K L), (le_max_left _ _).trans (le_max_left _ _),?_,?_,?_⟩
  · exact fun _ ht => (hM _ ht).trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact fun _ ht => (hK _ ht).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact fun _ ht => (hL _ ht).trans ((le_max_right _ _).trans (le_max_right _ _))

lemma near_map {B C : Input →L[ℝ] Input} (h : ‖B-C‖ ≤ δ)
    (hd : δ ≤ 1) (hb : ‖C‖ ≤ M) (hy : ‖y‖ ≤ M) (x : Input) :
    ‖B x-C y‖ ≤ δ*M + (M+1)*‖x-y‖ := by
  have h₀ : ‖B‖ ≤ M+1 :=
    (norm_le_norm_sub_add B C).trans ((add_le_add (h.trans hd) hb).trans_eq (add_comm _ _))
  rw [add_comm]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (B y) _).trans
  rw [← map_sub,← sub_apply]
  exact add_le_add (B.le_of_opNorm_le h₀ _) (((B-C).le_of_opNorm_le h y).trans
    (mul_le_mul_of_nonneg_left hy ((norm_nonneg _).trans h)))

lemma propagate {D : Variation hl a r₁ w} (H : Control D M)
    (P : PairMild p ε s T x (fun r => A₀ r (Y₁ r)) Y₁) (hs : 0 ≤ s) (ht : T ≤ r₁.t+1)
    (hd : δ ≤ 1) (hb : ∀ r ∈ Icc s T, ‖A₀ r - coefficient hl a r₁ r‖ ≤ δ)
    (hx : ‖x-D.path s‖ ≤ δ) (he : relative ε a ≤ δ) :
    ‖Y₁ T-D.path T‖ ≤ cost (M+1) (r₁.t+1) M (δ*M) δ := by
  have h₁ := H.one
  have h₂ := zero_le_one.trans h₁
  have h₃ := P.time
  have h₄ := D.solution.restrict hs h₃ ht
  have hg := fun r (hr : r ∈ Icc s T) => H.force r (Icc_subset_Icc hs ht hr)
  have hf (r : ℝ) (hr : r ∈ Icc s T) :=
    near_map (hb r hr) hd (H.op r (Icc_subset_Icc hs ht hr)) (H.path r (Icc_subset_Icc hs ht hr))
      (Y₁ r)
  have hδ := (relative_nn _ D.solution.pos).trans he
  apply (P.stability h₄ (by positivity : 0 < M+1) ((sub_le_self T hs).trans ht)
    (H.path _ ⟨hs,h₃.trans ht⟩) hg (hx.trans (le_mul_of_one_le_right hδ h₁))
    hf (right_mem_Icc.mpr h₃)).trans
  unfold cost
  have h₅ := (hs.trans h₃).trans ht
  gcongr

end FoldExit.Positive
