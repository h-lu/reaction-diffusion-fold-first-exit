module

public import Solution.Resolvent.SmoothFamilies

public section

/-! # Linear operations and multiplication on compared smooth families -/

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

lemma compared.weaken {E : Type} [NormedAddCommGroup E] {Y : Moment h a → ℕ → E}
    {e : Moment h a → ℝ} (hu : compared e Y) (he : ∀ s, e s ≤ err s) : compared err Y := by
  obtain ⟨C,hC,hb⟩ := hu
  exact ⟨C,hC,fun s => ⟨(hb s).1,(hb s).2.1,(hb s).2.2.trans
    (mul_le_mul_of_nonneg_left (he s) hC.le)⟩⟩

lemma Close.congr (hu : Close err Y) (he : ∀ (s : Moment h a) {k}, s.active k → Y s k = Y' s k) :
    Close err Y' :=
  ⟨fun j => (hu.smooth j).congr he,hu.pair.congr (fun s => he s s.left) (fun s => he s s.right)⟩

lemma Close.add (hu : Close err Y) (hv : Close err Y') :
    Close err (fun s k => Y s k+Y' s k) :=
  ⟨fun j => (hu.smooth j).add (hv.smooth j),hu.pair.add hv.pair⟩

lemma Close.sub (hu : Close err Y) (hv : Close err Y') :
    Close err (fun s k => Y s k-Y' s k) :=
  ⟨fun j => (hu.smooth j).sub (hv.smooth j),hu.pair.sub hv.pair⟩

lemma Close.neg (hu : Close err Y) :
    Close err (fun s k => -Y s k) := by
  refine ⟨?_,hu.pair.neg⟩
  intro j
  obtain ⟨C,hC,hb⟩ := hu.smooth j
  exact ⟨C,hC,fun s _ hk => by simpa using sob_smul (hb s hk) (-1)⟩

lemma Close.smul (hu : Close err Y) (hb : compared err g₁) :
    Close err (fun s k => g₁ s k • Y s k) := by
  refine ⟨?_,paired.smul hb hu.pair⟩
  obtain ⟨C,hC,hb⟩ := hb
  intro j
  refine (hu.smooth j).scalar hC ?_
  intro s k hk
  rw [← Real.norm_eq_abs]
  rcases hk with rfl|rfl
  · exact (hb s).1
  exact (hb s).2.1

lemma average_le (u : X) : ‖avg u‖ ≤ ‖u‖ :=
  lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) u 0

lemma Close.average (hu : Close err Y) :
    compared err (fun s k => avg (Y s k)) := by
  obtain ⟨A,hA,hb⟩ := hu.pair
  refine ⟨A,hA,fun s => ⟨(average_le _).trans (hb s).1,(average_le _).trans (hb s).2.1,?_⟩⟩
  exact (average_le (Y s s.rank-Y s 0)).trans (hb s).2.2

lemma Close.mean_zero (hu : Close err Y) :
    Close err (fun s k => Q (Y s k)) := by
  constructor
  · intro j
    obtain ⟨A,hA,hb⟩ := hu.smooth j
    exact ⟨A,hA,fun s _ hk => sob_Q (hb s hk)⟩
  obtain ⟨A,hA,hb⟩ := hu.pair
  exact ⟨A,hA,fun s => ⟨(norm_Q_le _).trans (hb s).1,(norm_Q_le _).trans (hb s).2.1,
    (q_dist _ _).trans (hb s).2.2⟩⟩

lemma Close.project (hu : Close err Y) (q : Aligned H a err) :
    Close err (fun s k => proj k (Y s k)) := by
  obtain ⟨A,hA,hb⟩ := hu.smooth (0+2*(p.h+1))
  obtain ⟨C,hC,hc⟩ := hu.pair
  refine regular.both (fun j => (hu.smooth j).project) (add_pos hA hC) ?_
  intro s
  have ht := (gain_tail (hb s s.left) s.rank).norm
  rw [div_eq_mul_one_div] at ht
  rw [proj_zero,add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Y s s.rank) _).trans (add_le_add ?_ (hc s).2.2)
  rw [norm_sub_rev]
  exact ht.trans (mul_le_mul_of_nonneg_left (q.floor s) hA.le)

lemma Close.product (hu : Close err Y) (hv : Close err Y') :
    Close err (fun s k => specMul p (Y s k) (Y' s k)) := by
  obtain ⟨A,hA,hb⟩ := hu.pair
  obtain ⟨C,hC,hc⟩ := hv.pair
  have hp := cost_pos p 0
  refine regular.both (fun j => (hu.smooth j).product (hv.smooth j))
    (by positivity : 0 < 2*(cost p 0*A*C)) ?_
  intro s
  have h₁ := strong_product (Convolution.controls.of_sob (sob_zero.mpr (hb s).1))
    ip.rp.fc.fb.hL (sob_zero.mpr (hc s).2.2)
  have h₂ := strong_product (Convolution.controls.of_sob (sob_zero.mpr (hb s).2.2))
    ip.rp.fc.fb.hL (sob_zero.mpr (hc s).2.1)
  rw [product_difference ip.rp.fc.fb.hL]
  exact (sob_add h₁ h₂).norm.trans_eq (by ring)

end FoldExit.Resolvent
