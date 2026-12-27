module

public import Solution.FiniteValue.ComparisonRange

@[expose] public section

/-! # The regularized value at a common distance from the fold -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.FiniteValue
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.CoeffError FoldExit.AiryAsymp
open FoldExit.LocalFlow FoldExit.Dual
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T L c r δ σ d D ε a : ℝ} {x : Input}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
  {f : ℕ → Input → Exit}
open FoldExit.Convolution MeasureTheory
variable {φ : Reaction} {u' v' w' y' : X} {g : Chart} {U V P Z Z' : ℝ → X}
  {α γ τ β₀ : ℝ}
open FoldExit.Correction
variable {H : Patch h}
variable {P' : ℝ → X}
variable {F G W : ℝ → ℝ} {d₁ d₂ ξ β : ℝ}
open FoldExit.Remaining
variable {err : Moment h a → ℝ}
variable {Y Y' : Moment h a → ℕ → X} {g₁ g₂ : Moment h a → ℕ → ℝ}
variable {i : Trial h}
open FoldExit.Resolvent
variable {Q : Selection h f} {F₀ : Upper.Context h}
variable {d₀ : RangeData h}

abbrev star (Q : Selection h f) (i : Trial h) (k : ℕ) := (Q.item k i.x).star

abbrev approx (Q : Selection h f) (i : Trial h) (k : ℕ) (r : ℝ) :=
  Q.path i k (i.finish-r) - Real.log r • residue i k

def constant (F : Upper.Context h) :=
  |finiteFactor F.box.layer F.op F.box.M|+1

lemma constant_pos (F : Upper.Context h) : 0 < constant F :=
  add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos

lemma approximation (F : Upper.Context h) (Q : Selection h f) (i : Trial h) (hk : i.active k)
    (hr : r ∈ Ioc 0 (B.b/4)) :
    ‖approx Q i k r-star Q i k‖ ≤ constant F*Real.sqrt r*logWeight r := by
  have he : (i.z k).T-i.atRank k (i.finish-r) = r := by rw [i.remaining,sub_sub_cancel]
  have ht : i.atRank k (i.finish-r) ∈ Ico (B.b/4) (i.z k).T := by
    have ha : B.b/4 ≤ i.finish-r := by linarith only [i.endpoints.1,hr.2]
    exact ⟨ha.trans (offset_bounds (sub_le_self _ hr.1.le) (i.valid hk)).1,
      sub_pos.mp (he.symm ▸ hr.1)⟩
  have hb := (Q.spec k _ i.member).1.regular_rate F.box.layer F.op h.hh i.member F.box.path ht
  change ‖regularized (i.z k).T (residue i k) (Q.item k i.x).P (i.atRank k (i.finish-r)) -
    star Q i k‖ ≤ finiteFactor F.box.layer F.op F.box.M *
      Real.sqrt ((i.z k).T-i.atRank k (i.finish-r))*logWeight ((i.z k).T-i.atRank k (i.finish-r)) at hb
  rw [regularized,he] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) (Real.sqrt_nonneg _))
    (logWeight_pos _).le)

lemma endpoint_approximation (F : Upper.Context h) (Q : Selection h f)
    (z : Test d₀) (hk : z.active k) :
    ‖approx Q z.toTrial k (z.precision^2)-star Q z.toTrial k‖ ≤
      constant F * loss p * z.rate := by
  have hp : 0 < z.precision := fine_pos p z.n
  have hh := approximation F Q _ hk (⟨sq_pos_of_pos hp,z.cut⟩ : z.precision^2 ∈ Ioc 0 (B.b/4))
  rw [Real.sqrt_sq hp.le,mul_assoc] at hh
  rw [mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_left (fine_log _ _) (constant_pos F).le)

lemma path_at_cutoff (d₀ : RangeData h) (Q : Selection h f) :
    ∃ C > (0:ℝ), ∀ z : Test d₀, ‖Q.path z.toTrial z.n (stop z.toTrial) -
      Q.path z.toTrial 0 (stop z.toTrial)‖ ≤ C*z.rate := by
  obtain ⟨L,hL,hb⟩ := path_comparison d₀.slice Q
  have := d₀.bound
  have := loss_pos p
  refine ⟨Real.exp (2*L)*(d₀.cost+L*loss p),by positivity,?_⟩
  intro z
  have hh := hb _ z.ready _ z.valid
  rw [stop,sub_sub_cancel] at hh
  refine hh.trans ?_
  rw [mul_assoc (Real.exp _),add_mul,mul_assoc L,mul_assoc L]
  exact mul_le_mul_of_nonneg_left (add_le_add (d₀.initial Q _ z.ready z.high)
    (mul_le_mul_of_nonneg_left (fine_log _ _) hL.le)) (Real.exp_pos _).le

end FoldExit.FiniteValue
