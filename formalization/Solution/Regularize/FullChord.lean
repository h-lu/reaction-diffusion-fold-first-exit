module

public import Solution.Regularize.PairSpace

public section

/-! # Lipschitz control for two different initial data at positive slow times -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Regularize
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
variable {o o' : Order}

lemma weak_lip (hl : 0 < p.L) (hψ : regularOn ψ R₀) (hc : 0 ≤ C)
    (hr : embedding p*C ≤ R₀) (k : ℕ) (ha : 0 ≤ A) : ∃ M > (0:ℝ),
    ∀ {ε K : ℝ} {u v u' v' : X}, Range p R₀ C ε u v → Range p R₀ C ε u' v' →
      Fields p k u v A → Fields p k u' v' A → weakPair p k (u'-u) (v'-v) K →
      ‖lower p k (react p ψ ε u' v' - react p ψ ε u v)‖ ≤ M*K := by
  obtain ⟨a,h₁,hu⟩ := chord_bound hl (hψ.partial (1,0,0)) hc hr k
  obtain ⟨b,h₂,hv⟩ := chord_bound hl (hψ.partial (0,1,0)) hc hr k
  have hd := Dual.cost_pos p k
  have hp := one_pos.trans_le h₁
  have hq := one_pos.trans_le h₂
  refine ⟨Dual.cost p k*(a*(1+A))+Dual.cost p k*(b*(1+A)),by positivity,?_⟩
  intro ε K u v u' v' h h' hw hw' hδ
  have hx := hu h h' hw.fast hw.slow hw'.fast hw'.slow
  have hy := hv h h' hw.fast hw.slow hw'.fast hw'.slow
  rw [react_chord hl hψ h h',sub_self,zero_smul,add_zero,map_add,add_mul]
  apply (norm_add_le _ _).trans
  exact add_le_add ((product_bound hl hx (by omega : k ≤ k+2) _).trans
    (mul_le_mul_of_nonneg_left hδ.1 (by positivity)))
    ((product_bound hl hy (by omega : k ≤ k+2) _).trans
    (mul_le_mul_of_nonneg_left hδ.2 (by positivity)))

lemma Order.lip (o : Order) (hl : 0 < p.L) (hψ : regularOn ψ R₀) (hc : 0 ≤ C)
    (hr : embedding p*C ≤ R₀) (ha : 0 ≤ A) : ∃ M > (0:ℝ),
    ∀ {ε K : ℝ} {u v u' v' : X}, Range p R₀ C ε u v → Range p R₀ C ε u' v' →
      Fields p o.rank u v A → Fields p o.rank u' v' A → o.pair p (u'-u) (v'-v) K →
      o.bound p (react p ψ ε u' v' - react p ψ ε u v) (M*K) := by
  cases o with
  | weak k => exact weak_lip hl hψ hc hr k ha
  | strong k =>
    obtain ⟨M,hm,hM⟩ := field_lip hl hψ hc hr k ha
    exact ⟨M,hm,fun h h' hw hw' hδ => hM h h' hw hw' ⟨hδ.1,hδ.2⟩⟩

theorem source_lip (h : Setup ip B m E b θ I) (ha : a ∈ Ioc (0:ℝ) 1) (o : Order) :
    ∃ L > (0:ℝ), ∀ {x y ε T t C}, Motion h x y ε T → t ∈ Icc 0 T → a ≤ ε*t →
      o.pair p (Injection.du m x y ε t) (Injection.dv m x y ε t) C →
      o.pair p (df p m x y ε t) (dg p m x y ε t) (L*C) := by
  obtain ⟨A,hA,hb⟩ := positive_fields h.smooth ha o.rank
  have hl := ip.rp.fc.fb.hL
  have hr := h.W.region
  obtain ⟨l₁,h₁,hf⟩ := o.lip hl hr.fast ip.hR_inc_pos.le hr.cover hA.le
  obtain ⟨l₂,h₂,hg⟩ := o.lip hl hr.slow ip.hR_inc_pos.le hr.cover hA.le
  refine ⟨max l₁ l₂,h₁.trans_le (le_max_left _ _),?_⟩
  intro x y ε T t C P ht hat hd
  have ht₁ : t ∈ Icc 0 (m.run 0 ε x).t := ⟨ht.1,ht.2.trans P.live.1⟩
  have ht₂ : t ∈ Icc 0 (m.run 0 ε y).t := ⟨ht.1,ht.2.trans P.live.2⟩
  have hu := actual_range h.H hr h.heR P.base P.param ht₁
  have hv := actual_range h.H hr h.heR P.perturbed P.param ht₂
  have h₃ := hb 0 x P.base ε P.param t ht₁ hat
  have h₄ := hb 0 y P.perturbed ε P.param t ht₂ hat
  have hc := Order.nn hd.1
  simp only [Injection.du,Injection.dv,errU,errV,proj_zero] at hd
  simp only [df,dg,drift_u_eq,drift_v_eq,proj_zero]
  exact ⟨Order.mono (hf hu hv h₃ h₄ hd) (mul_le_mul_of_nonneg_right (le_max_left _ _) hc),
    Order.mono (Order.mean (hg hu hv h₃ h₄ hd)) (mul_le_mul_of_nonneg_right (le_max_right _ _) hc)⟩

end FoldExit.Regularize
