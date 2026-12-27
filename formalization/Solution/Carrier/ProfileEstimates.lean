module

public import Solution.Carrier.ReferenceWave

@[expose] public section

/-! # Pointwise estimates for the carrier profile and its derivative -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Carrier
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
open FoldExit.Expansion
variable {D₀ : ℝ}
variable {A₀ : Damped.Constants h x}
open FoldExit.Damped FoldExit.Homogeneous
open FoldExit.Packets hiding packet
variable {hγ : 0 < γ} {z₁ : ℕ → X}

lemma profile_strong (hl : 0 < p.L) (hw : Sob p 1 w C)
    (hn : 0 < n) (j : ℕ) (hs : 0 ≤ s) :
    l2 p (mulXCLM p hl w (pulse p n j s)) ≤ pairCost p C * Real.exp (-s) :=
  pair_strong hl hw n j (abs_of_pos (Real.exp_pos _)).le (drift_bound hl hn j hs)

lemma profile_weak (hl : 0 < p.L) (hw : Sob p 1 w C)
    (hn : 0 < n) (j : ℕ) (hs : 0 ≤ s) :
    μ p n * ‖lower p 3 (mulXCLM p hl w (pulse p n j s))‖ ≤ pairCost p C * Real.exp (-s) :=
  pair_weak hl hw n j (abs_of_pos (Real.exp_pos _)).le (drift_bound hl hn j hs)

lemma profile_speed (hl : 0 < p.L) (hw : Sob p 1 w C)
    (hn : 0 < n) (hr : μ p (n+j) / μ p n ≤ 2) (hs : 0 ≤ s) :
    l2 p (mulXCLM p hl w (speedPacket p n j s)) ≤ pairCost p C * (2*Real.exp (-s)) := by
  apply pair_strong hl hw
  · rw [abs_neg,abs_of_pos (Real.exp_pos _)]
    exact le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num)
  rw [abs_mul,abs_neg,abs_of_nonneg (div_nonneg (mu_nonneg p _) (mu_nonneg p _))]
  exact mul_le_mul hr (drift_bound hl hn j hs) (abs_nonneg _) (by norm_num)

lemma profile_shift (hl : 0 < p.L) (hγ : 0 < γ) (w : X)
    (hn : 0 < n) (j : ℕ) (hs : 0 ≤ s) :
    ‖discrepancy p hγ n (mulXCLM p hl w (pulse p n j s))‖ ≤
      (‖beat hl hγ n 0 w‖ + ‖beat hl hγ n j w‖) * Real.exp (-s) :=
  pair_beat hl hγ w n j (abs_of_pos (Real.exp_pos _)).le (drift_bound hl hn j hs)

structure Snapshot (A : Damped.Constants h x) (y : Input) (ε T : ℝ) (d n j : ℕ) (α t : ℝ) : Prop
    extends Damped.Pulse A y ε T d n j α where
  fixed : Sob p 3 (settled p m x) A.L
  drift : μ p (n+j)/μ p n ≤ 2
  time : t ∈ Icc 0 T

lemma Snapshot.pos (P : Snapshot A₀ y ε T d n j α t) : 0 < n := by
  have := P.wave.large.two
  omega

lemma Snapshot.scaled (P : Snapshot A₀ y ε T d n j α t) : 0 ≤ ε*μ p n*t :=
  mul_nonneg (mul_nonneg P.wave.param.1.le (mu_nonneg _ _)) P.time.1

lemma Snapshot.amp (P : Snapshot A₀ y ε T d n j α t) : 0 ≤ waveAmp p n α :=
  height_nn _ _ _ P.wave.amp

abbrev refField (hl : 0 < p.L) (m : Family) (x : Input) (n j : ℕ) (α ε : ℝ) :=
  signal hl (settled p m x) n j α ε

abbrev refSpeed (hl : 0 < p.L) (m : Family) (x : Input) (n j : ℕ) (α ε : ℝ) :=
  velocity hl (settled p m x) n j α ε

lemma Snapshot.allow (P : Snapshot A₀ y ε T d n j α t) (s : ℝ) :
    let H := allowance A₀ n j α ε T s
    let f := fun i => ‖beat ip.rp.fc.fb.hL h.W.slope n i (settled p m x)‖
    f 0 + f j ≤ H ∧ (μ p n)⁻¹ ≤ H ∧ ε*μ p n ≤ H ∧ waveAmp p n α ≤ H ∧
      variation A₀.L (multiplier p m x n ε T s) (settled p m x) ≤ H := by
  intro H f
  have ha := P.amp
  have he := P.wave.param.1
  have hm := mu_nonneg p n
  have hv := variation_nn A₀.L (multiplier p m x n ε T s) (settled p m x)
  have hb : 0 ≤ f 0 + f j := add_nonneg (norm_nonneg _) (norm_nonneg _)
  unfold H allowance fixedLoss
  change f 0 + f j ≤ _ ∧ _
  refine ⟨?_,?_,?_,?_,?_⟩ <;> unfold f at * <;>
    linarith only [ha,mul_nonneg he.le hm,inv_nonneg.mpr hm,hv,hb]

end FoldExit.Carrier
