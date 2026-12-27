module

public import Solution.Positive.EndDifference

@[expose] public section

/-! # An exact correction for the difference of the two stopping times -/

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

def lastSlope (p : Model) (ε : ℝ) (r r' : Run) :=
  if r.t ≤ r'.t then endSlope p ε r' (commonTime r r') else endSlope p ε r (commonTime r r')

def sameTime (r r' : Run) := state r' (commonTime r r') - state r (commonTime r r')

lemma last_identity (p : Model) (ε : ℝ) (r r' : Run) :
    state r' r'.t - state r r.t = sameTime r r' + (r'.t-r.t) • lastSlope p ε r r' := by
  unfold sameTime lastSlope commonTime
  split
  next h =>
    rw [min_eq_left h,← end_identity]
    abel
  next h =>
    rw [min_eq_right (le_of_not_ge h),← neg_sub r.t r'.t,neg_smul,← end_identity]
    abel

lemma Approach.last (P : Approach J x a A ys e) :
    Tendsto (fun i => lastSlope p (e i) (m.run 0 (e i) x) (orbitRun m ys e i)) atTop
      (𝓝 (endVelocity p a (m.run 0 a x))) := by
  have hh := P.slope P.common (Eventually.of_forall fun _ => min_le_right _ _)
  have hh' := P.fixed.slope P.common (Eventually.of_forall fun _ => min_le_left _ _)
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  filter_upwards [Metric.tendsto_nhds.mp hh δ hd,Metric.tendsto_nhds.mp hh' δ hd] with i hi hi'
  unfold lastSlope
  split
  · exact hi
  · exact hi'

def normal : Input →L[ℝ] ℝ := avgCLM.comp (ContinuousLinearMap.fst ℝ X X)

def clock (d v : Input) := -normal d / normal v

def correction (ε : ℝ) (d v : Input) : Exit :=
  let a := clock d v
  let y := d + a • v
  (ε*a,y.2,y.1)

lemma correction_eq {r r' : Run} (hm : avg (r'.u r'.t) = avg (r.u r.t))
    (hv : normal (lastSlope p ε r r') ≠ 0) (c : ℝ) :
    c • (r'.exit ε - r.exit ε) =
      correction ε (c • sameTime r r') (lastSlope p ε r r') := by
  have hh : normal (state r' r'.t-state r r.t) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr hm
  rw [last_identity p ε,map_add,map_smul,smul_eq_mul] at hh
  have hc : clock (c • sameTime r r') (lastSlope p ε r r') = c*(r'.t-r.t) := by
    rw [clock,map_smul,smul_eq_mul,div_eq_iff hv,mul_assoc,
      show (r'.t-r.t)*normal (lastSlope p ε r r') = -normal (sameTime r r') from
        eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hh),mul_neg]
  have hu := congrArg (fun v : Input => c • v) (last_identity p ε r r')
  rw [smul_add,smul_smul] at hu
  simp only [correction,hc,← hu,Run.exit,Prod.mk_sub_mk,Prod.smul_mk,state,smul_eq_mul]
  rw [← mul_sub,mul_left_comm]

lemma correction_limit {d v : ℕ → Input} (he : Tendsto e atTop (𝓝 a))
    (hd : Tendsto d atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y)) (hy : normal y ≠ 0) :
    Tendsto (fun i => correction (e i) (d i) (v i)) atTop (𝓝 (correction a x y)) := by
  have hc := (((normal.continuous.tendsto _).comp hd).neg).div
    ((normal.continuous.tendsto _).comp hv) hy
  have hh := hd.add (hc.smul hv)
  exact (he.mul hc).prodMk_nhds (hh.snd_nhds.prodMk_nhds hh.fst_nhds)

end FoldExit.Positive
