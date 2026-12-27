module

public import Solution.Kick.KickSlice

@[expose] public section

/-! # Vanishing integrated forcing and transient costs -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Kick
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
variable {ys : ℕ → Input} {tr : ∀ i : ℕ, Trial p (e i) (τ/e i) w}

lemma Accurate.initial_lower (D : Accurate m x tr) (he : ∀ᶠ i in atTop, 0 < e i) (k : ℕ) :
    Tendsto (fun i => e i * ‖lower p k (-(tr i).ξ 0)‖) atTop (𝓝 0) := by
  refine squeeze_zero' (he.mono (fun _ hi => mul_nonneg hi.le (norm_nonneg _))) ?_ D.initial
  filter_upwards [he] with i hi
  rw [map_neg,norm_neg]
  apply mul_le_mul_of_nonneg_left _ hi.le
  exact (Correction.lower_antitone p (Nat.zero_le k) _).trans_eq (by rw [lower_zero])

def Trial.total (D : Trial p ε T w) (ip : IncomingParams p) (m : Family) (x y : Input)
    (τ : ℝ) (n : ℕ) (α σ t : ℝ) :=
  transitory ip m x τ n ε α w t + trialMass m x y σ D

lemma Batch.transient (P : Batch h x H α τ ys N e w) (D : Accurate m x tr) (ht : 0 ≤ τ) :
    Tendsto (fun i => mass (e i) (τ/e i) ((tr i).total ip m x (ys i) τ (N i) α
      (Separation.mass p H (N i) α))) atTop (𝓝 0) := by
  have hl := (transient_integral_limit ip P.freq P.positive ht P.amp P.pulse).add
    ((P.forcing D).const_mul τ)
  rw [mul_zero,add_zero] at hl
  refine hl.congr' ?_
  filter_upwards [P.live,P.freq.eventually (eventually_gt_atTop 0)] with i hi hn
  unfold Trial.total
  rw [mass_offset hi.time _ _ (transient_majorant ip hn P.amp _),
    mul_div_cancel₀ _ hi.param.1.ne']

lemma Batch.total_at (P : Batch h x H α τ ys N e w) (D : Accurate m x tr) (hs : 0 < s) :
    Tendsto (fun i => (tr i).total ip m x (ys i) τ (N i) α
      (Separation.mass p H (N i) α) (s/e i)) atTop (𝓝 0) := by
  have hl := (transient_limit ip P.freq P.positive hs P.amp P.pulse).add (P.forcing D)
  rw [add_zero] at hl
  exact hl

def Slice.cost (S : Slice J x H τ) (y : Input) (n : ℕ) (α : ℝ) (D : Trial p ε T w) :=
  Deep.budget p (H+5) ε T (Deep.gain p S.N₀ (H+5) (dissipation p B.b)) S.L (-D.ξ 0)
    (D.forcingError m x y (Separation.mass p H n α))
    (D.total ip m x y τ n α (Separation.mass p H n α))

lemma Slice.vanish (S : Slice J x H τ) (P : Batch h x H α τ ys N e w) (D : Accurate m x tr) :
    Tendsto (fun i => S.cost (ys i) (N i) α (tr i)) atTop (𝓝 0) := by
  let G := Deep.gain p S.N₀ (H+5) (dissipation p B.b)
  have hl := ((((D.initial_lower P.positive (H+5)).add (P.forcing D)).const_mul G).add
    ((P.transient D S.short.1.le).const_mul (G*S.L+1))).const_mul 2
  simp only [add_zero,mul_zero] at hl
  exact hl

end FoldExit.Kick
