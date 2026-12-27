module

public import Solution.Inner.CompactFast

@[expose] public section

/-! # Both fixed-window estimates for any realized observation -/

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

def fieldFactor (A : OperatorWindow ip) (N P : ℝ) := compactSlow N P (A.Gbound*(5/4))

def windowFactor (A : OperatorWindow ip) (Y U P L K N M : ℝ) :=
  max (fieldFactor A N P) (compactFast Y U (fieldFactor A N P+N*M) L K N)

lemma Arrival.compact {N : ℝ} (h : Arrival S J q₀ n e x z r H A a M w K C)
    (u : SurfaceBounds ip.rp.fc U) (hl : GraphRemainder ip L) (hw : ‖w‖ ≤ P)
    (j : CompactRange e a K C R σ) :
    let g := buildChart ip.rp.fc n
    let q := ScalarData.ofContact ip.rp.fc n z w
    let t := fastTime z e s
    let F := windowFactor A S.Y U P L K N M
    Profile q s N → s ∈ Icc (-R) (q.pole-σ) →
    t ∈ Icc 0 r.t ∧
    ‖r.u t-resting g z-(η e*q.W s) • phi g z‖ ≤ F*η e^2*ell e ∧
    ‖r.v t-z.v-(η e^2*s) • z.V‖ ≤ F*e*ell e := by
  intro g q t F hf hs
  let B₀ := fieldFactor A N P
  have hb : 0 < B₀ := by
    have := hf.pos
    have := (norm_nonneg _).trans hw
    have := A.hG
    unfold B₀ fieldFactor compactSlow
    positivity
  have hv := h.estimates
  obtain ⟨hs',hd,hx⟩ := hv.compact_errors h.range h.control j hs
  have h₁ := h.interval h.observation hs'
  have hs₁ : s < q.pole := hv.before hs'.2
  have he := h.he.1
  have he' := zero_lt_one.trans_le j.log
  have h₀ := hf.mean_estimate hv.coeff hs₁ he j.log hx
  rw [fieldError_eq (ip := ip) he] at hd
  have h₂ := compact_slow he j.log hw h.psi_bound (hf.rates hv.coeff hs₁ j.log).1 hd
  have h₃ := compact_displacement he hf.time (h.uniform.terminal h.red h.hb.1) h₂ hb.le
  have h₄ := h.fast_result u hl h₁ j.log
    (add_nonneg hb.le (mul_nonneg hf.pos.le h.uniform.pos.le)) h₃ (q.W s) h₀.1 h₀.2
  exact ⟨h.physical h₁,h₄.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_max_right _ _) (sq_nonneg _)) he'.le),
    h₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left _ _) he.le) he'.le)⟩

end FoldExit.Inner
