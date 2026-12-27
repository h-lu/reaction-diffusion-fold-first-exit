module

public import Solution.Inner.TrialNorm

@[expose] public section

/-! # Control of all scalar coefficients in a common compact range -/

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

def fieldError (p : Model) (n : ℕ) (g : Chart) (z : Contact)
    (w : X) (r : Run) (e s : ℝ) :=
  ‖fieldDiscrepancy p n g z w r e s‖ / e

lemma Window.psi_bound (h : Window S J q₀ n e x z r H A a M) :
    ‖psi p n (buildChart ip.rp.fc n) z‖ ≤ A.Gbound*(5/4) := by
  rw [← h.red.contact_slope h.chart]
  exact (h.red.field _ (right_mem_Icc.mpr h.red.red.1.le)).slope_norm A h.chart

lemma Window.band (h : Window S J q₀ n e x z r H A a M) (U : VelocityBounds ip.rp.fc C)
    {P : ℝ} (hw : ‖w‖ ≤ P) (h₀ : C ≤ K) (h₁ : C*M ≤ K) (h₂ : C*(A.Gbound*(5/4)) ≤ K)
    (h₃ : C*P ≤ K) (h₄ : readoutCost A M ≤ K) :
    (ScalarData.ofContact ip.rp.fc n z w).bounded K := by
  obtain ⟨hk,hc,hv,hm,_⟩ := h.point.constants U
  have hV := h.uniform.terminal h.red h.hb.1
  have hp := zero_le_one.trans U.one
  refine ⟨U.one.trans h₀,⟨hk.1,hk.2.trans h₀⟩,(h.uniform.near h.red).1,hc.trans h₀,
    ?_,?_,?_,(h.red.readout_bound A hV).trans h₄⟩
  · exact ((ContinuousLinearMap.le_of_opNorm_le _ hm _).trans
      (mul_le_mul_of_nonneg_left hV hp)).trans h₁
  · exact ((ContinuousLinearMap.le_of_opNorm_le _ hv _).trans
      (mul_le_mul_of_nonneg_left h.psi_bound hp)).trans h₂
  exact ((ContinuousLinearMap.le_of_opNorm_le _ hv _).trans
    (mul_le_mul_of_nonneg_left hw hp)).trans h₃

lemma fieldError_eq (he : 0 < e) :
    let q := ScalarData.ofContact ip.rp.fc n z w
    let t := fastTime z e s
    let j := buildChart ip.rp.fc n
    fieldError p n j z w r e s =
      ‖r.v t-z.v-((η e^2*s) • z.V+e • (w+q.logTerm e s • psi p n j z))‖/e := by
  intro q t j
  rw [fieldError,fieldDiscrepancy,innerTrial,trial_value _ _ _ he]
  rfl

end FoldExit.Inner
