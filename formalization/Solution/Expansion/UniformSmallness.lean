module

public import Solution.Expansion.EnergyEmbedding
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

/-! # A spatial modulus tending to zero at vanishing energy -/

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

lemma cap_limit (hl : 0 < p.L) (hc : 0 < c) (ha : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun i => ∑' j, cap p c (e i) j) atTop (𝓝 0) := by
  have ht := tendsto_tsum_of_dominated_convergence (𝓕:=atTop) (f:=fun i j => cap p c (e i) j)
    (g:=fun _ => (0:ℝ)) ((summable_inv_q hl).mul_left c⁻¹)
  simp only [tsum_zero] at ht
  refine ht ?_ (Eventually.of_forall fun i j => ?_)
  · intro j
    have h := ha.abs.min (tendsto_const_nhds (x:=c⁻¹ * (q p j)⁻¹))
    rw [abs_zero,min_eq_left (mul_nonneg (inv_pos.mpr hc).le (inv_pos.mpr (q_pos p j)).le)] at h
    exact h
  have hn := (inv_pos.mpr (q_pos p j)).le
  rw [cap,Real.norm_of_nonneg (le_min (abs_nonneg _) (mul_nonneg (inv_pos.mpr hc).le hn))]
  exact min_le_right _ _

def modulusSet (p : Model) (C a : ℝ) :=
  insert (0:ℝ) {y : ℝ | ∃ u : X, ‖u‖ ≤ C ∧ ‖lower p 1 u‖ ≤ a ∧ ∃ x, y = |value p u x|}

def modulus (p : Model) (C a : ℝ) := sSup (modulusSet p C a)

lemma modulus_le (hl : 0 < p.L) (hc : 0 < c) (C a : ℝ) :
    ∀ y ∈ modulusSet p C a, y ≤ Real.sqrt 2 * (c*C^2 + ∑' j, cap p c a j) := by
  rintro y (rfl|⟨u,hC,hu,x,rfl⟩)
  · have hs : 0 ≤ ∑' j, cap p c a j :=
      tsum_nonneg fun j => le_min (abs_nonneg _)
        (mul_nonneg (inv_pos.mpr hc).le (inv_pos.mpr (q_pos p j)).le)
    positivity
  exact sum_cap hl hc hC hu x

lemma modulus_bound (hl : 0 < p.L) (C a : ℝ) : BddAbove (modulusSet p C a) :=
  ⟨_,modulus_le hl one_pos C a⟩

lemma modulus_nn (hl : 0 < p.L) (C a : ℝ) : 0 ≤ modulus p C a :=
  le_csSup (modulus_bound hl C a) (mem_insert _ _)

lemma value_modulus (hl : 0 < p.L) (hC : ‖u‖ ≤ C) (hu : ‖lower p 1 u‖ ≤ a) (x : ℝ) :
    |value p u x| ≤ modulus p C a :=
  le_csSup (modulus_bound hl C a) (.inr ⟨u,hC,hu,x,rfl⟩)

lemma modulus_zero (hl : 0 < p.L) (C : ℝ) (ha : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun i => modulus p C (e i)) atTop (𝓝 0) := by
  apply tendsto_order.2
  refine ⟨fun _ h => Eventually.of_forall fun _ => h.trans_le (modulus_nn hl C _),?_⟩
  intro r hr
  have ht : Tendsto (fun c : ℝ => Real.sqrt 2 * (c*C^2)) (𝓝[>] 0) (𝓝 0) := by
    have ht' : Tendsto (fun c : ℝ => c) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_mul,mul_zero] using (ht'.mul_const (C^2)).const_mul (Real.sqrt 2)
  obtain ⟨c,hc,hc'⟩ := (eventually_mem_nhdsWithin.and (ht.eventually (gt_mem_nhds hr))).exists
  have h₁ := ((cap_limit hl hc ha).const_add (c*C^2)).const_mul (Real.sqrt 2)
  rw [add_zero] at h₁
  filter_upwards [h₁.eventually (gt_mem_nhds hc')] with i hi
  exact lt_of_le_of_lt (csSup_le ⟨0,mem_insert _ _⟩ (modulus_le hl hc C (e i))) hi

end FoldExit.Expansion
