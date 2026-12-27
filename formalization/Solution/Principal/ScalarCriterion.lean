module

public import Solution.Principal.SmallIntegral

@[expose] public section

/-! # A scalar Taylor estimate suffices for both actual forcing terms -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Principal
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

lemma spill_small (hl : 0 < p.L) (hj : 0 < j) (hn : Tendsto N atTop atTop)
    (H : Scaling e l) (hτ : 0 < τ) (hs : ∀ᶠ i in atTop, 0 < h₁ i) :
    Negligible τ e h₁ (fun i t => h₁ i * spill p (N i) j (e i) (l i) t) := by
  refine ⟨fun i t => h₁ i * spill p (N i) j (e i) (l i) t,?_,
    (spill_limit hl hj hn H hτ).congr' ?_⟩
  · filter_upwards [H.pos,H.positive,hs] with i hi hi' hs'
    exact ⟨(spill_majorant hl _ _ hi' hi _).left hs'.le,fun _ _ => le_rfl⟩
  filter_upwards [hs] with i hi
  rw [mass_left,inv_mul_cancel_left₀ hi.ne']

def SmallError (hl : 0 < p.L) (φ : Reaction) (m : Family) (x : Input) (fast : Bool)
    (d j : ℕ) (α τ : ℝ) (N : ℕ → ℕ) (e : ℕ → ℝ) :=
  Negligible τ e (unitSeq p fast d α N e) (fun i =>
    errorSize hl φ m x (waves p fast x j α (N i)) fast d (N i) j α (e i))

lemma source_limit (P : Base h x j α fast)
    (hn : Tendsto N atTop atTop) (he : Tendsto e atTop (𝓝[>] 0)) (ht : τ ∈ Ioc 0 θ)
    (hf : SmallError ip.rp.fc.fb.hL p.f m x fast d j α τ N e)
    (hg : SmallError ip.rp.fc.fb.hL p.g m x fast d j α τ N e) :
    SourceLimit ip m fast d x j α τ N e := by
  have hl := ip.rp.fc.fb.hL
  have H := scales hl hn he fast
  let σ := unitSeq p fast d α N e
  let Y := waves p fast x j α ∘ N
  let R := fun i => budget hl m x (Y i) fast d (N i) j α (e i) (τ/e i)
  have hp := hn.eventually (eventually_gt_atTop 0)
  have hs : ∀ᶠ i in atTop, 0 < σ i :=
    (hp.and H.positive).mono fun _ hi => change_pos hl hi.1 P.pos hi.2
  obtain ⟨A,hA,h₁⟩ := composition_bound h.W.region (weight_regular h.W.region h.W.region.fast fast d)
  obtain ⟨C,hC,h₂⟩ := composition_bound h.W.region (weight_regular h.W.region h.W.region.slow fast d)
  have hc := cost_pos p 0
  have hz := (spill_small hl P.index hn H ht.1 hs).scale
    (show 0 ≤ cost p 0*A + cost p 0*C by positivity)
  have hT := H.positive.mono fun _ hi => (div_pos ht.1 hi).le
  have hh := ((Negligible.add hf hg hT).add hz hT)
  refine negligible_estimate (X₂:=R) hh (H.positive.and hs) ht.1 ?_
  filter_upwards [P.live hn he ht,hp,hs] with i hi hi' hσ
  refine ⟨budget_majorant hi.toMotion fast d (N i) j α,?_⟩
  intro t ht'
  have hd := (hi.toMotion.pair ht').data.start
  refine (budget_bound hi.toMotion hi' P.pos ht' (h₁ hd) (h₂ hd) j).trans_eq ?_
  have alg (a b c : ℝ) : (σ i)⁻¹ * a + b*c = (σ i)⁻¹ * (a + b * (σ i*c)) := by
    rw [mul_add (σ i)⁻¹, mul_left_comm (σ i)⁻¹ b,inv_mul_cancel_left₀ hσ.ne']
  exact alg _ _ _

end FoldExit.Principal
