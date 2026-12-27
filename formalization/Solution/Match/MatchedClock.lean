module

public import Solution.Match.CorrectedEnergy

@[expose] public section

/-! # An equal-mean clock for two untruncated runs -/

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

structure Link (p : Model) (B : Box) (ε δ Y L : ℝ) (q r : Run) (s T : ℝ) (o : ℝ → ℝ) : Prop
    extends Twin p B ε δ Y L q r s where
  start : T ∈ Icc s q.t
  clock : Clock p 0 0 ε q r s T o

def fastGap (q r : Run) (o : ℝ → ℝ) (t : ℝ) := q.u t-r.u (o t)
def slowGap (q r : Run) (o : ℝ → ℝ) (t : ℝ) := q.v t-r.v (o t)

lemma Link.pair (P : Link p B ε δ Y L q r s T o) (ht : t ∈ Icc T q.t) :
    SourcePair p 0 ε 0 (q.u t) (q.v t) (r.u (o t)) (r.v (o t)) L :=
  P.force _ ⟨P.start.1.trans ht.1,ht.2⟩ _ (P.clock.range ht) (P.clock.equal _ ht).symm

lemma Link.rate (P : Link p B ε δ Y L q r s T o) (ht : t ∈ Icc T q.t)
    (hσ : 0 < σ) (w z : X) :
    ε*|1-Alignment.ratio p 0 0 ε q r t (o t)| ≤
      16*η ε*(L*(‖fastGap q r o t‖+‖slowGap q r o t-σ • w‖+budget w z*σ)) := by
  have hi := (P.pair ht).ratio P.left.eps P.coeff (P.right.speed _ (P.clock.range ht))
  have := eta_positive P.left.eps
  have := one_pos.trans_le P.one
  refine hi.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (by positivity))
  rw [add_zero,add_assoc]
  exact add_le_add le_rfl ((le_add_of_nonneg_right (norm_nonneg (σ • z))).trans
    (budget_bound hσ _ w z))

lemma Link.energy (P : Link p B ε δ Y L q r s T o) (ht : t ∈ Ioc T q.t)
    (hσ : 0 < σ) (hw : lap p w z) :
    ∃ d, HasDerivWithinAt (fun x => slowGap q r o x-σ • w) d (Iic t) t ∧
      inner ℝ d (slowGap q r o t-σ • w) ≤
        energyCost L Y*η ε*(‖fastGap q r o t‖+‖slowGap q r o t-σ • w‖+budget w z*σ)*
          ‖slowGap q r o t-σ • w‖ := by
  have hi := Ioc_subset_Icc_self ht
  have he := P.left.eps
  have hη := eta_positive he
  have hu : ε ≤ η ε := (eta_cube he).symm.le.trans
    (pow_le_of_le_one hη.le P.unit (by decide))
  obtain ⟨a⟩ := P.left.velocity _ ⟨P.start.1.trans hi.1,ht.2⟩
  obtain ⟨b⟩ := P.right.velocity _ (P.clock.range hi)
  have hg := corrected_source hσ P.one (P.pair hi).slow w z
  have hr := P.rate hi hσ w z
  have := budget_pos w z
  have hh := slow_energy he hu (zero_le_one.trans P.one) (by positivity)
    (corrected_lap hw σ a.lapV) b.lapV hg hr b.bound
  rw [sub_right_comm (q.v t) (σ • w)] at hh
  exact ⟨_,((a.slow.sub (P.clock.pull ht b.slow)).sub_const (σ • w)),hh⟩

end FoldExit.Match
