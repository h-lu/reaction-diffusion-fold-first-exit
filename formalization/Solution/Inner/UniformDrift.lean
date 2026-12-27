module

public import Solution.Inner.FlightDamping

@[expose] public section

/-! # Uniform control of the inhomogeneous transverse term along the section -/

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

def driftBound (A : OperatorWindow ip) (U M : ℝ) :=
  baseCost A 0 M + U*baseCost A 0 M

lemma Frame.drift_bound (h : Frame ip n z b) (A : OperatorWindow ip)
    (hu : SurfaceBounds ip.rp.fc U) (h₀ : ‖(buildChart ip.rp.fc n).lower z.v‖ < ip.R_inc)
    (hv : ‖z.V‖ ≤ M) :
    ‖drift p n (buildChart ip.rp.fc n) z b‖ ≤ driftBound A U M := by
  let g := buildChart ip.rp.fc n
  let f := firstResponse p n (g.U b z.v) z.v 0
  let W := baseRate p n g z b
  have h₁ : max ‖f‖ ‖W‖ ≤ baseCost A 0 M :=
    h.response A h₀ (show ‖(0:X)‖ ≤ 0 from norm_zero.le) hv
  have ht : ‖(avg f,W)‖ ≤ baseCost A 0 M := by
    rw [Prod.norm_def]
    exact (max_le_max (lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) f 0) le_rfl).trans h₁
  have he : alongSurface g b z.v f W = drift p n g z b := by
    have hh : stable p n g z b 0 = 0 := (sectionOp ip.rp.fc n z b).map_zero
    exact (h.linear A 0).trans (by rw [hh,add_zero])
  have hd := (hu.jets n _ (domain_hist h.valid)).first (by decide)
  change ‖drift p n g z b‖ ≤ _
  rw [← he,alongSurface]
  exact (norm_sub_le _ _).trans (add_le_add ((le_max_left _ _).trans h₁)
    (((fderiv ℝ (surface g) (b,z.v)).le_of_opNorm_le hd _).trans
      (mul_le_mul_of_nonneg_left ht (zero_le_one.trans hu.one))))

def sectionForce (p : Model) (n : ℕ) (g : Chart) (z : Contact) (o : ℝ → ℝ) :=
  fun s => drift p n g z (o s)

def sectionLinear {p : Model} (fc : FoldChartParams p) (n : ℕ) (z : Contact) (o : ℝ → ℝ) :=
  fun s => sectionOp fc n z (o s)

lemma Flight.force_bound (h : Flight S J q₀ n e x z r H A a M w K C L R U N)
    (ho : Orbit p n (buildChart ip.rp.fc n) z B o) :
    ∀ s ≤ 0, ‖sectionForce p n (buildChart ip.rp.fc n) z o s‖ ≤ driftBound A U M := by
  intro s hs
  have hl := (h.red.field z.T (right_mem_Icc.mpr h.red.red.1.le)).graph
  exact (Frame.interval h.red h.section (ho.maps hs)).drift_bound A h.surface hl
    (h.uniform.terminal h.red h.hb.1)

end FoldExit.Inner
