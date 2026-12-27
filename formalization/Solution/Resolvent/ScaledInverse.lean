module

public import Solution.Resolvent.StableComparison

public section

/-! # The full inverse multiplied by the square root of the time left -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Resolvent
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

lemma scaled_solve (s : Moment h a) (hk : s.active k) (w : X) :
    s.radius • solveLin ip.rp.fc k (s.slow k) w =
      (s.ratio k * (avg w - avg (Resolvent.linear s k (stable s k w)))) • direction s k +
      s.radius • stable s k w := by
  rw [Moment.ratio,Moment.slope,slope_eq (s.root hk).toRootField,solveLin,smul_add,smul_smul]
  congr 2
  exact (show ∀ c b d : ℝ, c * (b/d) = c/d*b from by intros; ring) _ _ _

lemma same_pair (q : Aligned H a err) {g : Moment h a → ℝ}
    (hb : ∀ s, g s ∈ Ioc 0 1) : compared err (fun s _ => g s) := by
  refine ⟨1,one_pos,fun s => ?_⟩
  have hm := (hb s).1
  simpa only [Real.norm_eq_abs,abs_of_pos hm,sub_self,abs_zero,one_mul] using
    And.intro (hb s).2 (And.intro (hb s).2 (q.positive s).le)

lemma radius_compare (q : Aligned H a err) :
    compared err (fun s _ => s.radius) := same_pair q fun s => ⟨s.radius_pos,s.radius_le⟩

lemma Close.solve (hu : Close err Y) (q : Aligned H a err) (hp : projected Y) :
    Close err (fun s k => s.radius • solveLin ip.rp.fc k (s.slow k) (Y s k)) := by
  have hz := stable_compare q hu hp
  have hr : compared err Moment.ratio :=
    compared.weaken (Y := Moment.ratio) (ratio_pair q.start) q.floor
  have hs : compared err (fun s k => s.ratio k *
      (avg (Y s k)-avg (Resolvent.linear s k (stable s k (Y s k))))) :=
    paired.mul hr (paired.sub hu.average (hz.linear q).average)
  exact (((direction_pair q).smul hs).add (hz.smul (radius_compare q))).congr
    fun s _ hk => (scaled_solve s hk _).symm

lemma solveLin_smul (fc : FoldChartParams p) (n : ℕ) (v w : X) (r : ℝ) :
    solveLin fc n v (r • w) = r • solveLin fc n v w := by
  simp only [solveLin,← solveStableNeg1CLM_apply,← smul_neg,map_smul,smul_add,smul_smul]
  have he (z : X) : avg (r • z) = r * avg z := rfl
  rw [he,he,← mul_sub,mul_div_assoc]

end FoldExit.Resolvent
