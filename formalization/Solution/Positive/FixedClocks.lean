module

public import Solution.Positive.VariableLimit

@[expose] public section

/-! # A comparison path for a nearby positive diffusion speed -/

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

def Variation.forcing (D : Variation hl a r₁ w) (s : ℝ) :=
  coefficient hl a r₁ s (D.path s)

def Variation.slow (D : Variation hl a r₁ w) (s : ℝ) := a⁻¹ • (D.forcing s).2

lemma Variation.mild_fast (D : Variation hl a r₁ w) :
    mild p 0 1 0 (Icc 0 (r₁.t+1)) 0 (fun s => (D.forcing s).1) (fun s => (D.path s).1) :=
  D.solution.project.1

lemma Variation.mild_slow (D : Variation hl a r₁ w) :
    mild p 0 a 0 (Icc 0 (r₁.t+1)) w (fun s => a • D.slow s) (fun s => (D.path s).2) := by
  simp only [slow,smul_inv_smul₀ D.solution.pos.ne']
  exact D.solution.project.2

lemma Variation.values (D : Variation hl a r₁ w) (ht : t ≤ r₁.t) :
    (D.forcing t).1 = fastLinear p (r₁.u t) (D.path t).1 (D.path t).2 ∧
    D.slow t = slowLinear p (r₁.u t) (r₁.v t) (D.path t).1 (D.path t).2 := by
  simp only [slow,forcing,coefficient,stoppedState,min_eq_left ht,op_same,
    inv_smul_smul₀ D.solution.pos.ne',state,and_self]

lemma advance_rescale (p : Model) (he : 0 < ε) (ha : 0 < a) (f : ℝ → X) (s : ℝ) :
    advance p a f (ε*s/a) = advance p ε (fun r => f (ε*r/a)) s := by
  let b := fun t => heat p (a*(ε*s/a-t)) (f t)
  have h (t : ℝ) : heat p (ε*(s-t)) (f (ε*t/a)) = b (ε/a*t) := by
    unfold b
    rw [div_mul_eq_mul_div,mul_sub a,mul_div_cancel₀ _ ha.ne',mul_div_cancel₀ _ ha.ne',mul_sub]
  rw [advance,advance]
  simp only [h]
  rw [intervalIntegral.integral_comp_mul_left b (div_pos he ha).ne',mul_zero,div_mul_eq_mul_div,
    smul_smul,inv_div, mul_div_cancel₀ _ he.ne']

structure Aligned (D : Variation hl a r₁ w) (d : Trial p ε T w) : Prop where
  pos : 0 < ε
  fastTime : T ≤ r₁.t+1
  slowTime : ε*T/a ≤ r₁.t+1
  fast : ∀ s, d.ξ s = (D.path s).1
  slow : ∀ s, d.η s = (D.path (ε*s/a)).2
  f : ∀ s, d.f s = (D.forcing s).1
  g : ∀ s, d.g s = D.slow (ε*s/a)

lemma align (D : Variation hl a r₁ w) (he : 0 < ε) (ht : T ≤ r₁.t+1)
    (ht' : ε*T/a ≤ r₁.t+1) : ∃ d : Trial p ε T w, Aligned D d := by
  have ha := D.solution.pos
  have hs : MapsTo (fun t => ε*t/a) (Icc 0 T) (Icc 0 (r₁.t+1)) := by
    intro r hr
    exact ⟨div_nonneg (mul_nonneg he.le hr.1) ha.le,
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr.2 he.le) ha.le).trans ht'⟩
  have hc : ContinuousOn (fun t => ε*t/a) (Icc 0 T) := by fun_prop
  have hf := D.mild_fast
  have hf' := mild_mono hf (Icc_subset_Icc_right ht)
  rw [← hf.1] at hf'
  refine ⟨⟨fun s => (D.path s).1,fun s => (D.path (ε*s/a)).2,fun s => (D.forcing s).1,
    fun s => D.slow (ε*s/a),hf',?_,D.solution.cont.snd.comp hc hs,
    D.solution.source.fst.mono (Icc_subset_Icc_right ht),
    (D.solution.source.snd.const_smul a⁻¹).comp hc hs⟩,
    he,ht,ht',fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  intro t hmem
  have hh := mild_advance ha.le (hs hmem) D.mild_slow
  dsimp only at hh
  rwa [mul_div_cancel₀ _ ha.ne',advance_rescale p he ha] at hh

end FoldExit.Positive
