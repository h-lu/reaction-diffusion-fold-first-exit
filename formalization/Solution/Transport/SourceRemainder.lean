module

public import Solution.Transport.CommonProjection

@[expose] public section

/-! # The discarded reaction modes and their effect on the energy inequality -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Transport
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.Recovery FoldExit.ReducedError FoldExit.CoeffError
variable {p : Model} {ip : IncomingParams p} {fc : FoldChartParams p} {gp : GraphParams p}
  {k i j n N l : ℕ} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E θ t s T e σ L D₀ : ℝ} {x : Input} {w y v u : X} {z z' : Contact}
  {r r' : Run} {h : Setup ip B m E b θ I} {H : OperatorWindow ip}
variable {Y : ℝ} {u' v' V W : X}

lemma reaction_tail (h : Setup ip B m E b θ I) (l : ℕ) :
    ∃ M > (0:ℝ), ∀ {e σ : ℝ} (P : Paths h l e σ) {t : ℝ}, t ∈ Icc (θ/e) P.stop →
      ‖high P.n (F p 0 e (P.run.u t) (P.run.v t))‖ ≤ M*σ^2 := by
  obtain ⟨C,hc,hb⟩ := positive_fields h.smooth ⟨h.width.pos,h.width.one⟩ (0+2*(2*l))
  obtain ⟨L,hl,hf⟩ := h.W.region.source (0+2*(2*l))
  refine ⟨L*(1+C),by positivity,?_⟩
  intro e σ P t ht
  obtain ⟨ht',hs⟩ := P.since ht
  have ht₁ : t ∈ Icc 0 P.run.t := ⟨ht'.1,(le_min_iff.mp ht'.2).1⟩
  have hr := actual_range h.H h.W.region h.heR P.member.2 P.param ht₁
  have hg := hf 0 hr.small hr.fast hr.slow (hb P.n _ P.member.2 _ P.param t ht₁ hs)
  exact (gain_tail (k := 0) (l := 2*l) hg.fast P.n).norm.trans (P.tail_square (by positivity))

def loss (e σ A : ℝ) := σ^2 + e*(σ+A)

lemma loss_nn (he : 0 ≤ e) (hs : 0 ≤ σ) (ha : 0 ≤ A) : 0 ≤ loss e σ A := by
  unfold loss
  positivity

lemma loss_le (he : e ≤ 1) (hs : 0 ≤ σ) (hs' : σ ≤ 1) :
    loss e σ A ≤ 2*σ+e*A := by
  unfold loss
  linarith only [mul_le_mul_of_nonneg_right he hs,mul_le_mul_of_nonneg_left hs' hs]

def changeCost (F Y K L M : ℝ) := 9/4 * (3*F*Y*K+M) + (K*L+K*((F+1)*Y))

lemma change_cost {F : ℝ} (he : 0 ≤ e) (hs : 0 ≤ σ) (ha : 0 ≤ A)
    (hf : 0 ≤ F) (hy : 0 ≤ Y) (hk : 0 ≤ K) (hl : 0 ≤ L) (hm : 0 ≤ M) :
    9/4 * (3*F*(Y*e)*(K*A)+M*σ^2) + (K*(e*(L*(σ+A)))+K*A*((F+1)*(Y*e))) ≤
      changeCost F Y K L M * loss e σ A := by
  have h₁ : e*(σ+A) ≤ loss e σ A := le_add_of_nonneg_left (sq_nonneg _)
  have h₂ := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hs) he).trans h₁
  have h₃ : σ^2 ≤ loss e σ A := le_add_of_nonneg_right (by positivity)
  unfold changeCost
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ K*L by positivity),
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 3*F*Y*K by positivity),
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ K*((F+1)*Y) by positivity),
    mul_le_mul_of_nonneg_left h₃ hm]

end FoldExit.Transport
