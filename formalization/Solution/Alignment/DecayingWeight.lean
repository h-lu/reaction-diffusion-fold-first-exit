module

public import Solution.Alignment.MatchedDynamics

@[expose] public section

/-! # An increasing envelope absorbing an initial transient of size sigma over eta -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Alignment
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.Recovery FoldExit.ReducedError FoldExit.CoeffError
variable {p : Model} {ip : IncomingParams p} {fc : FoldChartParams p} {gp : GraphParams p}
  {k i j n N l : ℕ} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E θ t s T e σ L D₀ : ℝ} {x : Input} {w y v u : X} {z z' : Contact}
  {r r' : Run} {h : Setup ip B m E b θ I} {H : OperatorWindow ip}
variable {Y : ℝ} {u' v' V W : X}
variable {D : LagBall ip} {S : StripData ip D B.b} {J : LagRates} {q₀ : ℝ}
variable {P : Transport.Paths h l e σ}
open FoldExit.Transport FoldExit.AiryPole FoldExit.AiryAsymp
variable {G₀ : SpatialWindow ip} {a U D₁ δ ξ τ : ℝ} {q : ScalarData} {g : Chart}
open FoldExit.Crossing
variable {u₀ v₀ f g₀ Z : X} {N₀ R₀ : ℝ}
variable {o : ℝ → ℝ} {s' t' : ℝ} {m₀ : ℕ}
variable {w₀ F₀ F₁ G₁ G₂ U₁ U₂ V₁ V₂ : X}
variable {γ A₀ : ℝ} {u₁ v₁ : ℝ → X} {z₀ : ℝ → ℝ}

def fastFactor (γ t : ℝ) := Real.exp (-γ*t)
def transientCost (γ K A₀ : ℝ) := K*A₀/γ
def slowExponent (γ K : ℝ) := K*(2*K/γ+2)+1

def weight (γ K A₀ e σ s t : ℝ) :=
  (A₀+1+transientCost γ K A₀)*σ*Real.exp (slowExponent γ K*η e*(t-s)) -
    transientCost γ K A₀*σ*fastFactor γ (t-s)

def weightBound (γ K A₀ : ℝ) :=
  (A₀+1+transientCost γ K A₀)*Real.exp (slowExponent γ K*(radius+2))

structure PositiveWeight (γ K A₀ e σ : ℝ) : Prop where
  gap : 0 < γ
  one : 1 ≤ K
  init : 0 < A₀
  eps : 0 < e
  cost : 0 < σ

lemma PositiveWeight.rate (j : PositiveWeight γ K A₀ e σ) : 0 < slowExponent γ K := by
  have := j.gap
  have := zero_lt_one.trans_le j.one
  unfold slowExponent
  positivity

lemma PositiveWeight.term (j : PositiveWeight γ K A₀ e σ) :
    0 < transientCost γ K A₀ := div_pos (mul_pos (zero_lt_one.trans_le j.one) j.init) j.gap

lemma PositiveWeight.inc (j : PositiveWeight γ K A₀ e σ) (s : ℝ) :
    Monotone (weight γ K A₀ e σ s) := by
  have := j.init
  have := j.term
  have := j.cost
  have := j.rate
  have := eta_positive j.eps
  intro x y hx
  refine sub_le_sub (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (sub_le_sub hx le_rfl) (by positivity))) (by positivity))
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (sub_le_sub hx le_rfl) (neg_nonpos.mpr j.gap.le)))
        (by positivity))

lemma weight_init (γ K A₀ e σ s : ℝ) : weight γ K A₀ e σ s s = (A₀+1)*σ := by
  simp [weight,fastFactor]
  ring

lemma PositiveWeight.lower (j : PositiveWeight γ K A₀ e σ) (ht : s ≤ t) :
    σ ≤ weight γ K A₀ e σ s t :=
  (le_mul_of_one_le_left j.cost.le (le_add_of_nonneg_left j.init.le)).trans
    ((weight_init γ K A₀ e σ s).symm.le.trans (j.inc s ht))

lemma PositiveWeight.upper (j : PositiveWeight γ K A₀ e σ) (ht : η e*(t-s) ≤ radius+2) :
    weight γ K A₀ e σ s t ≤ weightBound γ K A₀*σ := by
  have := j.init
  have := j.cost
  have := j.term
  have hh := mul_le_mul_of_nonneg_left ht j.rate.le
  rw [← mul_assoc] at hh
  unfold weight weightBound fastFactor
  exact (sub_le_self _ (by positivity)).trans ((mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr hh) (by positivity)).trans_eq (by ring))

lemma PositiveWeight.derivative (j : PositiveWeight γ K A₀ e σ) (s t : ℝ) :
    ∃ d, HasDerivAt (weight γ K A₀ e σ s) d t ∧
      slowExponent γ K*η e*weight γ K A₀ e σ s t + K*A₀*σ*fastFactor γ (t-s) ≤ d := by
  let L := slowExponent γ K*η e
  let R := transientCost γ K A₀
  have hd := (((((hasDerivAt_id' t).sub_const s).const_mul L).exp).const_mul
    ((A₀+1+R)*σ)).sub (((((hasDerivAt_id' t).sub_const s).const_mul (-γ)).exp).const_mul (R*σ))
  refine ⟨_,hd,?_⟩
  have he : R*γ = K*A₀ := div_mul_cancel₀ _ j.gap.ne'
  have hp : 0 < L := mul_pos j.rate (eta_positive j.eps)
  have hh := mul_nonneg hp.le (mul_nonneg (mul_nonneg j.term.le j.cost.le)
    (Real.exp_pos (-γ*(t-s))).le)
  change L*((A₀+1+R)*σ*Real.exp (L*(t-s))-R*σ*Real.exp (-γ*(t-s)))+
    K*A₀*σ*Real.exp (-γ*(t-s)) ≤ _
  rw [← he]
  unfold R at *
  linarith only [hh]

end FoldExit.Alignment
