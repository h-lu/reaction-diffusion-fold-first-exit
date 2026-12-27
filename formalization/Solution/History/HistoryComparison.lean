module

public import Solution.History.HistorySelection

@[expose] public section

/-! # Uniform comparison at arbitrary negative times -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.History
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.CoeffError FoldExit.AiryAsymp
open FoldExit.LocalFlow FoldExit.Dual
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T L c r δ σ d D ε a : ℝ} {x : Input}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
  {f : ℕ → Input → Exit}
open FoldExit.Convolution MeasureTheory
variable {φ : Reaction} {u' v' w' y' : X} {g : Chart} {U V P Z Z' : ℝ → X}
  {α γ τ β₀ : ℝ}
open FoldExit.Correction
variable {H : Patch h}
variable {P' : ℝ → X}
variable {F G W : ℝ → ℝ} {d₁ d₂ ξ β : ℝ}
open FoldExit.Remaining
variable {err : Moment h a → ℝ}
variable {Y Y' : Moment h a → ℕ → X} {g₁ g₂ : Moment h a → ℕ → ℝ}
variable {i : Trial h}
open FoldExit.Resolvent
variable {Q : Selection h f} {F₀ : Upper.Context h}
open FoldExit.FiniteValue
variable {d₀ : RangeData h}
variable {z : Contact} {ι : Type} {D' : Type} [NormedAddCommGroup D']
  {U₁ U₂ : Test d₀ → X}
variable {s₀ : ι → ℝ} {V₁ V₂ Y₁ Y₂ : ι → X} {c₁ c₂ : ι → ℝ} 
open FoldExit.ExitData FoldExit.AiryPole
open FoldExit.PoleData
variable {D₁ D₂ : ℝ → ℝ}
variable {J : Quadrature.Bounds d₀}
variable {W₀ : Type} [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
  {f₁ f₂ : ℝ → W₀}
open FoldExit.Quadrature
variable {o : ℝ → ℝ} {Z₀ : ℝ → ℝ → X} {z₀ : Test d₀}
open FoldExit.Outgoing
variable {D₀' : Tracks d₀ f}

structure Past (d₀ : RangeData h) where
  z : Test d₀
  t : ℝ
  nonpos : t ≤ 0

abbrev Past.rank (i : Past d₀) := i.z.n
abbrev Past.cost (i : Past d₀) := i.z.rate*(1+ -i.t)

lemma Past.rate_le (i : Past d₀) : i.z.rate ≤ i.cost :=
  le_mul_of_one_le_right (test_pos i.z).le (le_add_of_nonneg_right (neg_nonneg.mpr i.nonpos))

lemma past_pair {Y Z : Test d₀ → D'} (hy : paired Test.rate Y Z) :
    paired Past.cost (fun i : Past d₀ => Y i.z) (fun i => Z i.z) :=
  restrict_pair hy Past.z one_pos fun i => by rw [one_mul]; exact i.rate_le

lemma past_floor (d₀ : RangeData h) : CoeffError.floor p Past.rank (Past.cost (d₀:=d₀)) p.h :=
  fun i => i.rate_le

variable (D : Tracks d₀ f)

abbrev Past.height (i : Past d₀) (k : ℕ) := D.position i.z k i.t
abbrev Past.gap (i : Past d₀) (k : ℕ) := i.height D k-mean i.z k
abbrev Past.state (i : Past d₀) (k : ℕ) := (stage i.z k).v

lemma Past.inside (i : Past d₀) (k : ℕ) : i.gap D k ∈ Ioc 0 (width i.z k) :=
  (D.orbit i.z k).gap i.nonpos

lemma Past.clock (J : Bounds d₀) (i : Past d₀) (k : ℕ) :
    clockMap i.z k (i.gap D k)-clockMap i.z k (width i.z k) = i.t :=
  (D.orbit i.z k).clock (J.density i.z k) i.nonpos

lemma gap_distance (J : Bounds d₀) (i : Past d₀) (hc : 0 < C)
    (hv : Relative i.z i.rank 0 C ∧ Relative i.z 0 i.rank C) :
    |i.gap D i.rank-i.gap D 0| ≤
    3*J.N*(lip B.ρ*|width i.z i.rank-width i.z 0|+C*i.z.rate*(-i.t)) := by
  rcases le_total (i.gap D i.rank) (i.gap D 0) with he|he
  · exact distance_ordered J i.z (Or.inl rfl) (Or.inr rfl) hv.1 hc
      (i.inside D _) (i.inside D _) he (i.clock D J _) (i.clock D J _)
      (le_min (i.inside D _).2 (he.trans (i.inside D _).2))
  rw [abs_sub_comm]
  exact distance_ordered J i.z (Or.inr rfl) (Or.inl rfl) hv.2 hc
    (i.inside D _) (i.inside D _) he (i.clock D J _) (i.clock D J _)
    (le_min (he.trans (i.inside D _).2) (i.inside D _).2)

lemma gaps_pair (J : Bounds d₀) :
    paired Past.cost (fun i : Past d₀ => i.gap D i.rank) (fun i => i.gap D 0) := by
  obtain ⟨C,hC,hv⟩ := relative_both J
  obtain ⟨A,hA,ha⟩ := past_pair (width_pair J).bounds
  have hd := lip_pos h.H.hρ
  have hn := one_pos.trans_le J.one
  have hb (i : Past d₀) (k) : ‖i.gap D k‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (i.inside D k).1.le]
    exact (i.inside D k).2.trans (J.extent i.z k).2
  refine pair_of one_pos (fun i => ⟨hb i _,hb i _⟩)
    (by positivity : 0 < 3*J.N*(lip B.ρ*A+C)) ?_
  intro i
  rw [Real.norm_eq_abs,mul_assoc (3*J.N),add_mul,mul_assoc (lip B.ρ)]
  refine (gap_distance D J i hC (hv i.z)).trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (ha i).2.2 hd.le) ?_) (by positivity))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left zero_le_one) (test_pos i.z).le) hC.le

lemma past_inputs (J : Bounds d₀) :
    Inputs ip.rp.fc.fb.gp Past.cost (fun i : Past d₀ => i.height D i.rank)
      (fun i => i.height D 0) (fun i => i.state i.rank) (fun i => i.state 0) := by
  have ht := test_inputs d₀
  have hm := (paired.constant ht.close.nn B.ρ).sub (width_pair J).bounds
  have hp := (gaps_pair D J).add (past_pair hm)
  refine ⟨paired.pair ?_ (past_pair (slow_pair ht).pair),fun i => ht.left i.z,
    fun i => ht.right i.z,restrict_regular ht.full Past.z⟩
  exact hp.congr (fun i => by simp [Past.gap,width,lastGap,mean,meanAt,chart,Past.rank])
    (fun i => by simp [Past.gap,width,lastGap,mean,meanAt,chart])

end FoldExit.History
