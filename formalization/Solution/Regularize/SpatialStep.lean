module

public import Solution.Regularize.FullChord

@[expose] public section

/-! # One step of interior smoothing for the two full solutions -/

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

inductive Step : Order → Order → Prop where
  | weak (j : ℕ) : Step (.weak (j+1)) (.weak j)
  | strong (j : ℕ) : Step (.strong j) (.strong (j+1))

lemma Step.gain (ho : Step o o') (hK : Gain K) (he : 0 < ε) (hd : ε ≤ D)
    (hs : 0 ≤ s) (ht : t ≤ T) (ha : a ∈ Ioc (0:ℝ) 1) (h : a ≤ ε*(t-s)) (hm : 0 ≤ M)
    (hu : mild p 0 D 0 (Icc 0 T) w f U) (hf : ContinuousOn f (Icc 0 T))
    (hb : ∀ r ∈ Icc s T, o.bound p (U r) A ∧ o.bound p (f r) (D*M)) :
    o'.bound p (U t) (K*(diffusionFactor a*A+3*M)) := by
  cases ho with
  | weak j => exact interior_lower (j:=j) hK he hd hs ht ha h hm hu hf hb
  | strong j => exact interior_sob (j:=j) hK he hd hs ht ha h hm hu hf hb

def Estimate (h : Setup ip B m E b θ I) (k : ℕ) (o : Order) :=
  ∀ a ∈ Ioc (0:ℝ) 1, ∃ M > (0:ℝ), ∀ {x y ε T σ t}, Motion h x y ε T → 0 ≤ σ →
    smallPair p m x y ε T σ k 1 → t ∈ Icc 0 T → a ≤ ε*t →
    o.pair p (Injection.du m x y ε t) (Injection.dv m x y ε t) (M*σ)

lemma improve (ho : Step o o') (hi : Estimate h k o) : Estimate h k o' := by
  intro a ha
  have ha' : a/2 ∈ Ioc (0:ℝ) 1 := ⟨half_pos ha.1,(half_le_self ha.1.le).trans ha.2⟩
  obtain ⟨M,hm,hM⟩ := hi _ ha'
  obtain ⟨L,hl,hL⟩ := source_lip h ha' o
  obtain ⟨K,hK⟩ := gain_exists
  have hk := hK.1
  have hd := one_pos.trans_le (Smoothing.factor_ge ha'.1)
  refine ⟨K*(diffusionFactor (a/2)*M+3*(L*M)),by positivity,?_⟩
  intro x y ε T σ t P hσ hb ht hat
  have he := P.param.1
  let s := a/2/ε
  have hs : 0 ≤ s := div_nonneg ha'.1.le he.le
  have hd' : ε*s = a/2 := mul_div_cancel₀ _ he.ne'
  have hdt : a/2 ≤ ε*(t-s) := by rw [mul_sub,hd']; linarith only [hat]
  have hx (r : ℝ) (hr : r ∈ Icc s T) :
      o.pair p (Injection.du m x y ε r) (Injection.dv m x y ε r) (M*σ) ∧
      o.pair p (df p m x y ε r) (dg p m x y ε r) (L*(M*σ)) := by
    have h₁ : r ∈ Icc 0 T := ⟨hs.trans hr.1,hr.2⟩
    have h₂ : a/2 ≤ ε*r := hd'.symm.trans_le (mul_le_mul_of_nonneg_left hr.1 he.le)
    have h₃ := hM P hσ hb h₁ h₂
    exact ⟨h₃,hL P h₁ h₂ h₃⟩
  have hn : 0 ≤ L*(M*σ) := by positivity
  rw [show K*(diffusionFactor (a/2)*M+3*(L*M))*σ =
    K*(diffusionFactor (a/2)*(M*σ)+3*(L*(M*σ))) by ring]
  obtain ⟨hu,hv⟩ := actual_mild P
  refine ⟨ho.gain hK he P.unit hs ht.2 ha' hdt hn hu P.free.2.2 ?_,
    ho.gain hK he le_rfl hs ht.2 ha' hdt hn hv ((slow_source_cont P).const_smul ε) ?_⟩
  · intro r hr
    rw [one_mul]
    exact ⟨(hx r hr).1.1,(hx r hr).2.1⟩
  · intro r hr
    exact ⟨(hx r hr).1.2,Order.scale (hx r hr).2.2 he⟩

end FoldExit.Regularize
