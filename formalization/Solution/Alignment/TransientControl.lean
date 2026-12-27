module

public import Solution.Alignment.DecayingWeight

public section

/-! # Using fast damping to dominate the slow growth at any first contact -/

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

lemma Dynamics.fast_bound (q : Dynamics p e σ K s t u₁ v₁ z₀)
    (hp : 0 < p.L) (j : PositiveWeight (μ p 1/2) K A₀ e σ)
    (hu : ‖u₁ s‖ ≤ A₀*σ/η e) (hT : T ∈ Icc s t)
    (hv : ∀ x ∈ Icc s T, ‖v₁ x‖ ≤ weight (μ p 1/2) K A₀ e σ s x) :
    let γ := μ p 1/2
    ‖u₁ T‖ ≤ fastFactor γ (T-s)*(A₀*σ/η e) + 2*K/γ*weight γ K A₀ e σ s T := by
  intro γ
  let B := weight γ K A₀ e σ s
  have hk := zero_le_one.trans j.one
  have hb := j.cost.trans_le (j.lower hT.1)
  have hh := normal_decay (w := 0) hp hT.1 (d := 2*K*B T)
    (mul_nonneg (by positivity) hb.le) (q.fastCont.mono (Icc_subset_Icc_right hT.2))
  simp only [sub_zero] at hh
  refine (hh ?_).trans (add_le_add (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le)
    (le_of_eq (by unfold B γ; ring)))
  intro x hx
  obtain ⟨d,hd,h⟩ := q.fast x ⟨hx.1,hx.2.trans hT.2⟩
  have h₁ := (hv x (Ioc_subset_Icc_self hx)).trans (j.inc s hx.2)
  refine ⟨d,hd,h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))⟩
  exact (mul_le_mul_of_nonneg_left (add_le_add h₁ (j.lower hT.1)) hk).trans_eq
    (by unfold B γ; ring)

lemma weight_rate {V₀ : ℝ} (j : PositiveWeight γ K A₀ e σ) (ht : s ≤ t)
    (hu : U ≤ fastFactor γ (t-s)*(A₀*σ/η e)+2*K/γ*weight γ K A₀ e σ s t)
    (hv : V₀ ≤ weight γ K A₀ e σ s t) :
    ∃ d, HasDerivAt (weight γ K A₀ e σ s) d t ∧ K*η e*(U+V₀+σ) < d := by
  obtain ⟨d,hd,he⟩ := j.derivative s t
  have hk := zero_lt_one.trans_le j.one
  have hp := eta_positive j.eps
  have hb := j.lower ht
  have hx := mul_pos hp (j.cost.trans_le hb)
  have hh := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hu hv) hb) (mul_pos hk hp).le
  have hf : K*η e*(fastFactor γ (t-s)*(A₀*σ/η e)) = K*A₀*σ*fastFactor γ (t-s) := by
    field_simp
  refine ⟨d,hd,lt_of_lt_of_le ?_ he⟩
  unfold slowExponent
  linarith only [hh,hx,hf]

end FoldExit.Alignment
