module

public import Solution.Inner.QuadratureMaps

@[expose] public section

/-! # Uniform bounds for the densities after subtraction -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t θ M C d K : ℝ} {n : ℕ} {x : Input} {z : Contact} {r : Run} {v w : X}
variable {a b s Y : ℝ} {V : X} {A : OperatorWindow ip} {H : SpatialWindow ip}
open FoldExit.AiryPole FoldExit.AiryAsymp
variable {R σ L U P : ℝ} {ψ : X}
variable {T : ℝ}
variable {N : ℝ} {q : ScalarData} {g : Chart}
open MeasureTheory FoldExit.Outgoing
variable {k c l : ℝ} {f : ℝ → ℝ} {G₀ : ℝ → X}

def timeDensityCost (N : ℝ) := 384*N^2
def slowDensityCost (N P Q : ℝ) := 32*(N*P+2*N*Q)

structure FrozenEstimates (f : ℝ → ℝ) (G₀ : ℝ → X) (k c : ℝ) (ψ : X)
    (d N P Q : ℝ) : Prop where
  fold : k ∈ Icc (1/4) N
  cubic : |c| ≤ N
  slope : ‖ψ‖ ≤ Q
  positive : 0 ≤ P
  lower : ∀ b ∈ Ioc (0:ℝ) d, b^2/8 ≤ f b
  velocity : ∀ b ∈ Ioc (0:ℝ) d, |f b-k*b^2| ≤ 2*N*b^3
  remainder : ∀ b ∈ Ioc (0:ℝ) d, |f b-k*b^2-c*b^3| ≤ N*b^4
  field : ∀ b ∈ Ioc (0:ℝ) d, ‖G₀ b-b • ψ‖ ≤ P*b^2
  regular : ∀ b ∈ Ioc (0:ℝ) d, ∀ᶠ y in 𝓝 b, ContinuousAt f y ∧ ContinuousAt G₀ y

variable {Q : ℝ}

lemma FrozenEstimates.kpos (h : FrozenEstimates f G₀ k c ψ d N P Q) : 0 < k :=
  (by norm_num : (0:ℝ)<1/4).trans_le h.fold.1

lemma FrozenEstimates.pos (h : FrozenEstimates f G₀ k c ψ d N P Q)
    (hb : b ∈ Ioc (0:ℝ) d) : 0 < f b :=
  (div_pos (sq_pos_of_pos hb.1) (by norm_num : (0:ℝ)<8)).trans_le (h.lower _ hb)

lemma FrozenEstimates.time (h : FrozenEstimates f G₀ k c ψ d N P Q) :
    BoundedDensity (timeDensity f k c) d (timeDensityCost N) := by
  have hk := h.kpos
  have hn := hk.trans_le h.fold.2
  constructor
  · intro b hb
    filter_upwards [h.regular _ hb,lt_mem_nhds hb.1,
      (h.regular _ hb).self_of_nhds.1.eventually (lt_mem_nhds (h.pos hb))] with y hy hp hv
    change 0 < y at hp
    change 0 < f y at hv
    exact ((continuousAt_const.div hy.1 hv.ne').sub (continuousAt_const.div
      (continuousAt_const.mul (continuousAt_id.pow 2)) (mul_pos hk (sq_pos_of_pos hp)).ne')).add
        (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
          (mul_pos (sq_pos_of_pos hk) hp).ne')
  intro b hb
  rw [Real.norm_eq_abs]
  refine (time_bound hb.1 hk (by norm_num : (0:ℝ)<1/8)
    (by linarith only [h.lower _ hb] : 1/8*b^2 ≤ f b)
    (h.velocity _ hb) (h.remainder _ hb)).trans ?_
  rw [timeDensityCost,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h.fold.2 hn.le,
    mul_le_mul_of_nonneg_right h.cubic hn.le,mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) h.fold.1 2) (sq_nonneg N)]

lemma FrozenEstimates.slow (h : FrozenEstimates f G₀ k c ψ d N P Q) :
    BoundedDensity (slowDensity f G₀ k ψ) d (slowDensityCost N P Q) := by
  have hk := h.kpos
  have hn := hk.trans_le h.fold.2
  have hp := h.positive
  have hq := (norm_nonneg _).trans h.slope
  constructor
  · intro b hb
    filter_upwards [h.regular _ hb,lt_mem_nhds hb.1,
      (h.regular _ hb).self_of_nhds.1.eventually (lt_mem_nhds (h.pos hb))] with y hy hz hv
    change 0 < y at hz
    change 0 < f y at hv
    exact ((hy.1.inv₀ hv.ne').smul hy.2).sub
      (((continuousAt_const.mul continuousAt_id).inv₀ (mul_pos hk hz).ne').smul continuousAt_const)
  intro b hb
  have hv : ‖G₀ b-0-b • ψ‖ ≤ P*b^2 := by rw [sub_zero]; exact h.field _ hb
  have hh := field_bound hb.1 hk (by norm_num : (0:ℝ)<1/8)
    (by linarith only [h.lower _ hb] : 1/8*b^2 ≤ f b) (h.velocity _ hb) hv
  rw [sub_zero] at hh
  refine hh.trans ?_
  rw [slowDensityCost,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h.fold.2 hp,
    mul_le_mul_of_nonneg_left h.slope hn.le,mul_le_mul_of_nonneg_left
      h.fold.1 (show 0 ≤ N*P+2*N*Q by positivity)]

end FoldExit.Inner
