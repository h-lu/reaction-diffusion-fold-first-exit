module

public import Solution.Inner.UniformCosts

public section

/-! # Realization of the comparison inequalities on the actual solution -/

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

lemma Window.comparison {R E U L P : ℝ}
    (h : Window S J q₀ n e x z r H A a M)
    (F : VelocityBounds ip.rp.fc C) (G : SurfaceBounds ip.rp.fc U) (l : GraphRemainder ip L)
    (c : Costs S J B.ρ M H A C R E U L P K) (hw : ‖w‖ ≤ R) (ht : allowed z r e a t) :
    let j := buildChart ip.rp.fc n
    let q := ScalarData.ofContact ip.rp.fc n z w
    HeatBounds p z (psi p n j z) w a P →
    ‖fieldDiscrepancy p n j z w r e (-length a)‖ ≤ E*e^(17/16:ℝ) →
    t ≤ q.pole-a^16 →
    Comparison q e a K t (scaledMean j z r e) (fieldError p n j z w r e) := by
  intro j q heat hi hp
  have ha := h.powers
  have hb := h.band F hw c.speed c.velocity c.slope c.star c.stable
  have ht' := hp.trans_lt (sub_lt_self _ (pow_pos ha.pos 16))
  refine ⟨hb,ha,(abs_le.mp ht.1).1,hp,h.initial_error c.mean,
    field_error_entry ha c.entry hi,fun s hs => h.mean_regular (h.interval ht hs),
    fun _ _ => div_nonneg (norm_nonneg _) h.he.1.le, h.continuous_field ht w hb ht',?_,?_⟩
  · intro s hs hx hd y hy
    have h₁ := h.interval ht hs
    exact h.mean_error F h₁ hw c.speed c.linear c.square c.mixed hb hx hd
      (h.step h₁ G c.step c.response y hy)
  intro s hs t' ht'
  exact h.transfer G l c.initialHeat c.derivHeat c.source c.psi heat
    (h.interval ht ⟨hs.1.trans ht'.1,ht'.2⟩) ⟨hs.1,ht'.1⟩ hb
      (ht'.2.trans_lt (hp.trans_lt (sub_lt_self _ (pow_pos ha.pos _))))

lemma small_heat_window (hb : 0 < B.b) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), 2*unitOf e^60 ≤ B.b/2 := by
  have h : Tendsto (fun e => 2*unitOf e^60) (𝓝[>] 0) (𝓝 0) := by
    simpa using (unit_tendsto.pow 60).const_mul 2
  exact h.eventually_le_const (half_pos hb)

end FoldExit.Inner
