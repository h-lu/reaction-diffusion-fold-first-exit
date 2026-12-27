module

public import Solution.Principal.ScalarCriterion

@[expose] public section

/-! # Identifying the spatial Hessian with the frozen two-variable germ tests -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Expansion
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

def smoothNear (φ : Reaction) (z : ℝ × ℝ) :=
  ∀ᶠ y : ℝ × ℝ in 𝓝 z, ContDiffAt ℝ ∞ φ (y.1,y.2,0)

lemma twice_at_zero (hs : smoothNear φ z₀) (i : ℕ) :
    testD i (zeroParam φ) z₀ = zeroParam (hessian i φ) z₀ := by
  have hd := hs.self_of_nhds
  have hx : FoldExit.du (zeroParam φ) =ᶠ[𝓝 z₀] zeroParam (dx φ) :=
    hs.mono fun _ h => at_zero_dx h
  have hy : FoldExit.dv (zeroParam φ) =ᶠ[𝓝 z₀] zeroParam (dy φ) :=
    hs.mono fun _ h => at_zero_dy h
  have hd' (a : State) : ContDiffAt ℝ ∞ (partialR φ a) (z₀.1,z₀.2,0) :=
    (hd.fderiv_right (by simp)).clm_apply contDiffAt_const
  unfold testD hessian
  split_ifs
  · exact (Entry.dv_congr hy).self_of_nhds.trans (at_zero_dy (hd' _))
  · exact (Entry.du_congr hy).self_of_nhds.trans (at_zero_dx (hd' _))
  exact (Entry.du_congr hx).self_of_nhds.trans (at_zero_dx (hd' _))

lemma point_smooth (h : Entry.RegularPoint p b) :
    ∀ᶠ z in 𝓝 (Entry.point p b), smoothNear p.f z ∧ smoothNear p.g z :=
  (eventually_eventually_nhds.mpr h.smooth).mono fun _ hz =>
    ⟨hz.mono fun _ hi => contDiffAt_f_reaction hi.1,hz.mono fun _ hi => hi.2⟩

def Below (φ : Reaction) (d : ℕ) (z : ℝ × ℝ) :=
  ∀ i < d, zeroParam (hessian i φ) z = 0

def cancellation (p : Model) (B : Box) (z : ℝ × ℝ) :=
  ∀ d, index p B = some d → Below p.f d z ∧ Below p.g d z

lemma cancel_near (h : Entry.RegularPoint p B.b) :
    ∀ᶠ z in 𝓝 (Entry.point p B.b), cancellation p B z := by
  cases hi : index p B with
  | none =>
    exact Eventually.of_forall fun _ _ he => absurd (hi.symm.trans he) (by simp)
  | some d =>
    have hh : ∀ᶠ z in 𝓝 (Entry.point p B.b), ∀ i ∈ Finset.range d,
        testD i (Entry.fast p) z = 0 ∧ testD i (Entry.slow p) z = 0 :=
      (eventually_all_finset _).mpr fun i hi' => Entry.lower_tests h hi (Finset.mem_range.mp hi')
    filter_upwards [hh,point_smooth h] with z hz hs d' hd
    obtain rfl := Option.some.inj (hd.symm.trans hi)
    exact ⟨fun i hi' => (twice_at_zero hs.1 i).symm.trans (hz i (Finset.mem_range.mpr hi')).1,
      fun i hi' => (twice_at_zero hs.2 i).symm.trans (hz i (Finset.mem_range.mpr hi')).2⟩

end FoldExit.Expansion
