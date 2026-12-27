module

public import Solution.Match.MatchedClock

public section

/-! # A common comparison system for the two field errors and the time error -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Match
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
variable {H : OperatorWindow ip}
open FoldExit.Span
variable {B₀ : Bounds h a}
variable {α β : ℝ → ℝ}
variable {F₀ W₀ D₀ Z : ℝ} {z₀ : Contact}
variable {d : FactorsX B₀}
open FoldExit.Crossing FoldExit.AiryPole FoldExit.AiryAsymp
variable {τ ρ : ℝ} {e g ξ χ : ℕ → ℝ} {qs : ℕ → Run}
variable {ι : Type} {l : Filter ι} {S : ℝ} {hs : τ < S}
variable {N : ι → ℕ} {uT : ι → ℝ}
open FoldExit.Sensitivity
variable {W : Sensitivity.Domain ip B m} {y₀ : ℝ × X}
open FoldExit.Phase
variable {hS : S ∈ Ioo τ (contact p 0 m x).T}
open FoldExit.RegularArc
variable {ρ' τ' : ℝ} {R₁ : Linearized W (down p x.2)}
variable {ys : ℕ → Input}
open FoldExit.Shift
open FoldExit.Alignment
variable {o : ℝ → ℝ} {s' t' T' D' A' : ℝ}
open FoldExit.Restart
variable {y₁ y₂ G₁ G₂ V₁ V₂ : X} {Z₁ : ℝ → ℝ} {ζ κ₁ : ℝ}

theorem Link.system (P : Link p B ε δ Y L q r s T o) (hσ : 0 < σ) (hw : lap p w z)
    (c : ℝ) :
    Dynamics p ε (budget w z*σ) (energyCost L Y) T q.t (fastGap q r o)
      (fun t => slowGap q r o t-σ • w) (fun t => timeGap ε o t-c*σ) := by
  have hi := Icc_subset_Icc P.start.1 (le_refl q.t)
  have he := P.left.eps
  have hη := eta_positive he
  have hn := zero_le_one.trans P.one
  have h₀ := budget_pos w z
  obtain ⟨_,h₁,h₂⟩ := energy_cost P.one P.left.one
  refine ⟨(P.left.fast.mono hi).sub (P.right.fast.comp P.clock.cont P.clock.range),
    ((P.left.slow.mono hi).sub (P.right.slow.comp P.clock.cont P.clock.range)).sub
      continuousOn_const,(continuousOn_const.mul (continuousOn_id.sub P.clock.cont)).sub
      continuousOn_const,?_,fun _ ht => P.energy ht hσ hw,?_⟩
  · intro x hx
    have ht := Ioc_subset_Icc_self hx
    have ht' := P.clock.range ht
    obtain ⟨a⟩ := P.left.velocity x (hi ht)
    obtain ⟨b⟩ := P.right.velocity _ ht'
    have hf := P.pair ht
    refine ⟨_,a.fast.sub (P.clock.pull hx b.fast),?_⟩
    refine (fast_energy hf.equal a.lapU b.lapU (P.right.positive ht') b.fluct hf.fast).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
    rw [← mul_assoc,add_zero]
    refine mul_le_mul h₁ ?_ (norm_nonneg _) (zero_le_one.trans (energy_cost P.one P.left.one).1)
    exact (le_add_of_nonneg_right (norm_nonneg (σ • z))).trans (budget_bound hσ _ w z)
  intro x hx
  have hb := P.rate (Ioc_subset_Icc_self hx) hσ w z
  refine ⟨_,((((hasDerivAt_id' x).hasDerivWithinAt.sub (P.clock.deriv _ hx)).const_mul ε).sub_const
    (c*σ)),?_⟩
  rw [abs_mul,abs_of_pos he]
  let A := ‖fastGap q r o x‖+‖slowGap q r o x-σ • w‖+budget w z*σ
  have ha : 0 ≤ A := by unfold A; positivity
  refine hb.trans ?_
  change 16*η ε*(L*A) ≤ energyCost L Y*η ε*A
  linarith only [mul_le_mul_of_nonneg_right h₂ (mul_nonneg hη.le ha)]

end FoldExit.Match
