module

public import Solution.Positive.LiveParameters

@[expose] public section

/-! # Continuity of the exit time under simultaneous perturbations -/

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

structure Approach (J : Upper.Context h) (x : Input) (a A : ℝ) (xs : ℕ → Input) (e : ℕ → ℝ) : Prop where
  model : quadraticModel p
  base : x ∈ ball p B
  limit : Live J a A
  parameters : Tendsto e atTop (𝓝 a)
  inputs : Tendsto xs atTop (𝓝 x)
  data : ∀ᶠ i in atTop, Live J (e i) A ∧ xs i ∈ ball p B

abbrev orbitRun (m : Family) (xs : ℕ → Input) (e : ℕ → ℝ) (i : ℕ) :=
  m.run 0 (e i) (xs i)

lemma Approach.gap (P : Approach J x a A xs e) :
    ∃ q : ℕ → ℝ, Tendsto q atTop (𝓝 0) ∧ ∀ᶠ i in atTop,
      ∀ s ∈ Icc 0 (commonTime (orbitRun m xs e i) (m.run 0 a x)),
      ‖state (orbitRun m xs e i) s - state (m.run 0 a x) s‖ ≤ q i := by
  let r := m.run 0 a x
  have hh := run_mild h P.base P.limit.param
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hh.source
  let M := max ‖pulled p x‖ C
  have h₁ := (tendsto_iff_norm_sub_tendsto_zero.mp P.inputs).add
    ((relative_limit P.parameters).mul_const M)
  rw [zero_mul,add_zero] at h₁
  refine ⟨fun i => baseCost ip a r.t M (e i) (xs i) x,
    cost_limit P.parameters h₁ _ _ _,?_⟩
  filter_upwards [P.data] with i hi t ht
  exact base_gap J P.model hi.2 P.base hi.1.param P.limit.param (le_max_left _ _)
    (fun _ hs => (hC _ hs).trans (le_max_right _ _)) ht

lemma time_control (h₁ : separates B.ρ r₁) (h₂ : separates B.ρ r₂)
    (hp : 0 < r₁.t) (hp' : 0 < r₂.t)
    (hu : avg (r₁.u r₁.t) = B.ρ) (hv : avg (r₂.u r₂.t) = B.ρ) :
    rise B.ρ * min 1 |r₁.t-r₂.t| ≤
      ‖state r₁ (commonTime r₁ r₂)-state r₂ (commonTime r₁ r₂)‖ := by
  have hh := earlier_mean (B:=B) h₁ h₂ hp hp' hu hv
  dsimp only at hh
  have hd (u v : X) : avg u - avg v = avg (u-v) := (map_sub avgCLM u v).symm
  rw [hd] at hh
  exact hh.trans ((mean_le _).trans (le_max_left _ _))

lemma Approach.time (P : Approach J x a A xs e) :
    Tendsto (fun i => (orbitRun m xs e i).t) atTop (𝓝 (m.run 0 a x).t) := by
  obtain ⟨q,hq,hb⟩ := P.gap
  have hr := rise_pos h.H.hρ
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  filter_upwards [P.data,hb,hq.eventually (gt_mem_nhds (mul_pos hr (lt_min one_pos hd)))]
    with i hi hh hm
  have h₁ := hi.1.pos hi.2
  have h₂ := P.limit.pos P.base
  have h₃ := time_control (B:=B) (hi.1.separation hi.2) (P.limit.separation P.base)
    h₁ h₂ (hi.1.hits hi.2) (P.limit.hits P.base)
  have h₄ := lt_of_mul_lt_mul_left (h₃.trans_lt ((hh _ (right_mem_Icc.mpr
    (le_min h₁.le h₂.le))).trans_lt hm)) hr.le
  rw [Real.dist_eq]
  exact (min_lt_iff.mp h₄).resolve_left (not_lt.mpr (min_le_left _ _)) |>.trans_le (min_le_right _ _)

end FoldExit.Positive
