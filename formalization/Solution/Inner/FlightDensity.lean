module

public import Solution.Inner.DensityBounds

@[expose] public section

/-! # Uniform quadrature data on the full outgoing mean segment -/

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

def frozenDiff (p : Model) (n : ℕ) (g : Chart) (z : Contact) (b : ℝ) :=
  source p n g (critical g z+b) z.v-slow p n g z.v

def lastGap (g : Chart) (z : Contact) (B : Box) := B.ρ-critical g z

lemma Flight.gap (h : Flight S J q₀ n e x z r H A a M w K C L R U N) :
    lastGap (buildChart ip.rp.fc n) z B ∈ Icc (B.ρ/2) 1 := by
  unfold lastGap
  obtain ⟨h₁,h₂⟩ := abs_le.mp h.location
  constructor <;> linarith only [h₁,h₂,h.hρ,h.section_small.1]

lemma Flight.frozen (h : Flight S J q₀ n e x z r H A a M w K C L R U N)
    (hP : GraphRemainder ip P) :
    let g := buildChart ip.rp.fc n
    FrozenEstimates (frozenSpeed p n g z) (frozenDiff p n g z)
      (κ p n g z) (cubic p n g z) (psi p n g z)
      (lastGap g z B) N (sourceCost A P) (A.Gbound*(5/4)) := by
  intro g
  have ha : ∀ b ∈ Ioc 0 (lastGap g z B), critical g z+b ∈ Icc (critical g z) B.ρ :=
    fun b hb => ⟨le_add_of_nonneg_right hb.1.le,add_le_of_le_sub_left hb.2⟩
  have hf := fun b hb => Frame.interval h.red h.section (ha b hb)
  have hg := fun b (hb : b ∈ Ioc 0 (lastGap g z B)) =>
    h.point.lower h.rates h.chart h.location h.section_small (Ioc_subset_Icc_self hb)
  obtain ⟨hk,hc,_⟩ := h.point.constants h.rates
  have hp := hP.pos
  have hG := A.hG
  refine ⟨hk,hc,h.psi_bound,by unfold sourceCost; positivity,fun b hb => (hg b hb).2,
    fun b hb => (hg b hb).1,?_,?_,?_⟩
  · intro b hb
    exact h.point.pure h.rates (domain_iff.mp (hf b hb).valid).1
  · intro b hb
    have hs := frozen_source h.red A h.chart hP (hf b hb)
    dsimp only at hs
    rw [add_sub_cancel_left] at hs
    exact hs
  intro b hb
  obtain ⟨h₁,h₂⟩ := smooth_section (z := z) ip.rp.fc.fb.hL h.chart
    (h.red.red.2.2.1 z.T (right_mem_Icc.mpr h.red.red.1.le)) h.red.contact_low (ha b hb)
  have h₃ : ContinuousAt (fun y => critical g z+y) b := continuousAt_const.add continuousAt_id
  filter_upwards [h₃.eventually (h₁.eventually (by simp)),
    h₃.eventually (h₂.eventually (by simp))] with y hy hy'
  have ht : ContinuousAt (fun y => critical g z+y) y := continuousAt_const.add continuousAt_id
  exact ⟨hy.continuousAt.comp ht,(hy'.continuousAt.comp ht).sub continuousAt_const⟩

end FoldExit.Inner
