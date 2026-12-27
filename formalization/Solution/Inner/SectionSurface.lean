module

public import Solution.Inner.NormalApprox

public section

/-! # Taylor expansion on the slice of fixed exit mean -/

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
variable {o : ℝ → ℝ} {Q : ℝ}
variable {Z : ℝ → ℝ → X} {fc : FoldChartParams p}

lemma Flight.end_frame (h : Flight S J q₀ n e x z r H A a M w K C L R U N) :
    Frame ip n z B.ρ := by
  rw [← h.hit]
  exact (h.physical_data h.terminal).2.2.2.1

lemma Flight.section_rate (h : Flight S J q₀ n e x z r H A a M w K C L R U N) (v : X) :
    ‖sectionD (buildChart ip.rp.fc n) z B v‖ ≤ U*‖v‖ := by
  have h₀ := h.surface.jets n _ (domain_hist h.end_frame.valid)
  rw [sectionD,surface_v (h₀.diff (by decide))]
  simpa [Prod.norm_def] using jet_apply (v := ((0:ℝ),v)) h₀ (by decide)

lemma Flight.section_error (h : Flight S J q₀ n e x z r H A a M w K C L R U N) :
    let g := buildChart ip.rp.fc n
    ‖g.U B.ρ (r.v r.t)-g.U B.ρ z.v-sectionD g z B (r.v r.t-z.v)‖ ≤
      U*(slowSize S J B.ρ M A)^2*e*a^6 := by
  intro g
  have hx := h.physical_data h.terminal
  obtain ⟨_,q,_⟩ := h.actual hx.1
  have hv := q.path
  rw [h.hit] at hv
  have hu := h.end_frame.valid
  have hh := JetBound.linear_error (d:=((0:ℝ),r.v r.t-z.v)) (domain_convex _)
    (fun y hy => h.surface.jets n y (domain_hist hy)) (by decide) hu (by simpa using hv)
  have hr : ‖g.U B.ρ (r.v r.t)-g.U B.ρ z.v-sectionD g z B (r.v r.t-z.v)‖ ≤
      U*‖r.v r.t-z.v‖^2 := by
    rw [sectionD,surface_v ((h.surface.jets n _ (domain_hist hu)).diff (by decide))]
    simp [Prod.norm_def] at hh
    exact hh
  have hU := zero_le_one.trans h.surface.one
  refine hr.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hx.2.2.2.2.1 2) hU).trans ?_)
  rw [mul_pow,← pow_mul,← mul_assoc,h.powers.parameter,mul_assoc _ (a^96),← pow_add]
  exact mul_le_mul_of_nonneg_left (h.powers.order (by decide)) (by positivity)

end FoldExit.Inner
