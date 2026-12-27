module

public import Solution.Alignment.TransientBarrier

@[expose] public section

/-! # Removing the fast transient at the terminal time -/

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

lemma past_decay (j : PositiveWeight γ K A₀ e σ) (hd : 0 < δ)
    (ht : δ/8 ≤ η e*(t-s)) :
    fastFactor γ (t-s)*(A₀*σ/η e) ≤ 8*A₀/(γ*δ)*σ := by
  have hp := eta_positive j.eps
  have hg := j.gap
  have h : γ*δ ≤ 8*η e*Real.exp (γ*(t-s)) := by
    linarith only [mul_le_mul_of_nonneg_left ht hg.le,hp,
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp (γ*(t-s))) hp.le]
  have h₁ := j.init
  have h₂ := j.cost
  rw [fastFactor,neg_mul,Real.exp_neg]
  field_simp
  linarith only [h]

def finalBound (γ K A₀ δ : ℝ) :=
  8*A₀/(γ*δ)+(2*K/γ+1)*weightBound γ K A₀

lemma final_bound_pos (hg : 0 < γ) (hk : 1 ≤ K) (ha : 0 < A₀) (hd : 0 < δ) :
    0 < finalBound γ K A₀ δ := by
  have := zero_lt_one.trans_le hk
  unfold finalBound weightBound transientCost
  positivity

lemma Dynamics.endpoint (q : Dynamics p e σ K s t u₁ v₁ z₀)
    (hp : 0 < p.L) (j : PositiveWeight (μ p 1/2) K A₀ e σ)
    (hu : ‖u₁ s‖ ≤ A₀*σ/η e) (hv : ‖v₁ s‖ ≤ A₀*σ) (hz : |z₀ s| ≤ A₀*σ)
    (hd : 0 < δ) (ht : η e*(t-s) ∈ Icc (δ/8) (radius+2)) :
    let D := finalBound (μ p 1/2) K A₀ δ
    ‖u₁ t‖ ≤ D*σ ∧ ‖v₁ t‖ ≤ D*σ ∧ |z₀ t| ≤ D*σ := by
  intro D
  have hst := sub_nonneg.mp (nonneg_of_mul_nonneg_right
    ((by positivity : 0 ≤ δ/8).trans ht.1) (eta_positive j.eps))
  have h₀ := q.barrier hp j hu hv hz (right_mem_Icc.mpr hst)
  have h₁ := q.fast_bound hp j hu (right_mem_Icc.mpr hst)
    (fun _ hx => (q.barrier hp j hu hv hz hx).1.le)
  have hg := j.gap
  have hk := zero_lt_one.trans_le j.one
  have hs := j.cost
  have ha := j.init
  have h₂ := j.upper ht.2
  have hb : 0 < weightBound (μ p 1/2) K A₀ := by unfold weightBound transientCost; positivity
  have h₃ : weightBound (μ p 1/2) K A₀ ≤ D := by
    unfold D finalBound
    exact le_add_of_nonneg_of_le (by positivity)
      (le_mul_of_one_le_left hb.le (le_add_of_nonneg_left (by positivity)))
  have hh := h₂.trans (mul_le_mul_of_nonneg_right h₃ hs.le)
  refine ⟨h₁.trans ?_,h₀.1.le.trans hh,h₀.2.le.trans hh⟩
  unfold D finalBound
  linarith only [past_decay j hd ht.1,mul_le_mul_of_nonneg_left h₂
    (show 0 ≤ 2*K/(μ p 1/2) by positivity),mul_pos hb hs]

end FoldExit.Alignment
