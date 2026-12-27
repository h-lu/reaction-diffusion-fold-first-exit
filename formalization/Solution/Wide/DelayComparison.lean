module

public import Solution.Wide.DelayRemainder

@[expose] public section

/-! # Passing the uniform expansion to moving data -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Wide
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
open FoldExit.Tails FoldExit.LocalFlow FoldExit.Dual FoldExit.Recovery
open FoldExit.Transport MeasureTheory
variable {p : Model} {B : Box} {m : Family} {x y : Input}
  {i j k n : ℕ} {a t s c C K E b θ ε L A M T D γ σ δ Y R : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {J : Upper.Context h} {r q : Run}
  {u v w z u₀ v₀ u' v' : X} {U V f : ℝ → X}
open FoldExit.CoeffError FoldExit.SmoothGraph
open FoldExit.Span FoldExit.Shift FoldExit.Match FoldExit.Sensitivity FoldExit.Relaxation
variable {W : Sensitivity.Domain ip B m} {H : ℕ} {N φ ψ : ℕ → ℕ} {ys : ℕ → Input} {e g ξ μ₀ : ℕ → ℝ}
variable {lam : Option ℝ} {hl : 0 < p.L} {F₀ : ℕ → Input → Exit} {τ E' : ℝ} {A₀ : Airy} {a₀ b₀ : Exit}

def offset (p : Model) (B : Box) (m : Family) (ε : ℝ) (x : Input) : Exit :=
  (η ε^2)⁻¹ • (actual 0 m ε x-base 0 B m (down p x.2))

def coefficient (p : Model) (B : Box) (m : Family) (A : Airy) (x : Input) : Exit :=
  second p 0 (m.graph 0) (contact p 0 m x) B A

lemma offset_limit (hr : expansion p B m A₀ F₀ E) (hE : 0 < E)
    (he : Tendsto e atTop (𝓝[>] 0)) (hy : ∀ᶠ i in atTop, ys i ∈ ball p B)
    (hc : Tendsto (coefficient p B m A₀ ∘ ys) atTop (𝓝 a₀)) :
    Tendsto (fun i => offset p B m (e i) (ys i)) atTop (𝓝 a₀) := by
  obtain ⟨C,hC,hb⟩ := expansion_bound hr
  have h₁ := ((unit_tendsto.comp he).pow 31).const_mul (34*C)
  rw [zero_pow (by decide : 31 ≠ 0),mul_zero] at h₁
  have h₂ : Tendsto (fun i => offset p B m (e i) (ys i)-coefficient p B m A₀ (ys i))
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h₁)
    filter_upwards [hy,he.eventually scale_eventually,he.eventually (Ioo_mem_nhdsGT hE)]
      with i hi ha hi'
    exact delay_bound (z:=terms p 0 B m A₀ F₀ (ys i)) (a₀:=actual 0 m (e i) (ys i))
      ha hC.le (hb 0 _ hi).1 ((hb 0 _ hi).2 _ hi')
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using h₂.add hc

def based (p : Model) (B : Box) (m : Family) (x : Input) (ys : ℕ → Input)
    (g : ℕ → ℝ) (i : ℕ) : Exit :=
  (g i)⁻¹ • (base 0 B m (down p (ys i).2)-base 0 B m (down p x.2))

lemma offset_difference (he : 0 < ε) (s : ℝ) :
    s⁻¹ • (actual 0 m ε y-actual 0 m ε x) -
      s⁻¹ • (base 0 B m (down p y.2)-base 0 B m (down p x.2)) =
    (η ε^2/s) • (offset p B m ε y-offset p B m ε x) := by
  rw [offset,offset,← smul_sub,← smul_sub,smul_smul,div_eq_inv_mul,mul_assoc,
    mul_inv_cancel₀ (sq_pos_of_pos (eta_positive he)).ne',mul_one]
  congr 1
  abel

end FoldExit.Wide
