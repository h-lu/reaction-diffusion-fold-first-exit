module

public import Solution.Coupling.ColumnComparison

@[expose] public section

/-! # A sampled fast layer and two vanishing errors imply the probe trace -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Coupling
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
variable {P : Layer p} {layers : ℕ → Layer p} {D : Trial p ε T w}
  {tr : ∀ i, Trial p (e i) (τ/e i) w}
variable {err : ℕ → ℝ → ℝ}
open FoldExit.Probe
open FoldExit.Separation hiding mass
variable {R₁ : Linearized W (down p x.2)}
variable {H : Columns} {B₁ B₂ : ℝ → X →L[ℝ] X} {hl : 0 < p.L}

def Measured (ip : IncomingParams p) (m : Family) (x : Input) (τ γ K : ℝ) (e l : ℕ → ℝ)
    (F G : ℕ → ℝ → X) (a₁ b₁ : ℝ → ℝ → X →L[ℝ] X) (f g : ℝ → X) :=
  Sample γ K e l
    (fun i => leadingOp ip.rp.fc.fb.hL (e i) (m.run 0 (e i) x) (τ/e i))
    (fun i => watchingOp ip.rp.fc.fb.hL (e i) (m.run 0 (e i) x) (τ/e i))
    F G a₁ b₁ f g

def accurate (ip : IncomingParams p) (m : Family) (x : Input) (ys : ℕ → Input)
    (τ : ℝ) (k : ℕ) (e h₁ l : ℕ → ℝ) (F G : ℕ → ℝ → X) :=
  Tendsto (fun i => mass (e i) (τ/e i)
    (sourceCost ip.rp.fc.fb.hL k m x (ys i) (e i) (h₁ i) (l i) (F i) (G i))) atTop (𝓝 0)

structure Fitted (R₁ : Linearized W (down p x.2)) (w : X)
    (tr : ∀ i, Trial p (e i) (τ/e i) w) (k : ℕ) : Prop where
  entrance : Tendsto (fun i => e i * ‖(tr i).ξ 0‖) atTop (𝓝 0)
  mass : Tendsto (fun i => Convolution.mass (e i) (τ/e i)
    (trialCost ip.rp.fc.fb.hL k (tr i) (m.run 0 (e i) x))) atTop (𝓝 0)
  snapshot : Tendsto (fun i => (tr i).η (τ/2/e i)) atTop (𝓝 (R₁.path w (τ/2)))

def controlOn (h : Setup ip B m E b θ I) (x : Input) (k : ℕ) (L : ℝ) :=
  ∀ {ε T : ℝ} {y : Input}, Motion h x y ε T →
    ∀ t ∈ Icc 0 T, Controlled p k (dissipation p B.b) L (actual p ε (m.run 0 ε x) t)

theorem measured_trace (P : Base h x j α fast) (hn : Tendsto N atTop atTop)
    (he : Tendsto e atTop (𝓝[>] 0))
    (hy : ys = waves p fast x j α ∘ N) (hs : h₁ = unitSeq p fast d α N e)
    (ht : τ ∈ Ioc 0 θ) (hsmall : ∃ n, Cut p L n ∧
      τ * feedback (Deep.gain p n (depth p d) (dissipation p B.b)) L ≤ 1/2)
    (hL : 0 ≤ L) (hc : controlOn h x (depth p d) L)
    (hm : Measured ip m x τ γ K e l F G a₁ b₁ f g)
    (ha : accurate ip m x ys τ (depth p d) e h₁ l F G)
    (hw : total p a₁ b₁ f g = QCLM (total p a₁ b₁ f g))
    (hw' : w = total p a₁ b₁ f g) (hf : Fitted R₁ w tr (depth p d)) :
    Trace h x ys e h₁ R₁ (total p a₁ b₁ f g) := by
  subst w ys
  let cost := fun i => sourceCost ip.rp.fc.fb.hL (depth p d) m x (waves p fast x j α (N i))
    (e i) (h₁ i) (l i) (F i) (G i)
  let miss := fun i => trialCost ip.rp.fc.fb.hL (depth p d) (tr i) (m.run 0 (e i) x)
  have hh := P.live hn he ht
  obtain ⟨C,hC,hb⟩ := hm.control
  refine trace_of_bounds (err:=fun i t => cost i t + miss i t)
    P hn he rfl hs ht hsmall hw (capture hm p ht.1) ?_ hf.entrance ?_ hf.snapshot
  · filter_upwards [hh,hb] with i hi hi'
    exact column_bounds hi.toMotion hL (hc hi.toMotion) hi'.1.cont hi'.2.cont (tr i) _ _
  have ht' := Tendsto.add ha hf.mass
  rw [add_zero] at ht'
  refine ht'.congr' ?_
  filter_upwards [hh,hb] with i hi hi'
  exact (mass_add (e i) hi.time (bill_majorant hi.toMotion
    (continuous_concentrate hi'.1.cont _ _) (continuous_concentrate hi'.2.cont _ _) _ _)
    (trial_majorant hi.toMotion (tr i) _)).symm

end FoldExit.Coupling
