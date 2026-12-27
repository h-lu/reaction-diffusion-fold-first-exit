module

public import Solution.Resolvent.PathOperators

public section

/-! # Regularity of the fast tangent and comparison of the transverse maps -/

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

lemma compared.bound (hu : compared err g₁) :
    ∃ C > (0:ℝ), ∀ (s : Moment h a) {k}, s.active k → |g₁ s k| ≤ C := by
  obtain ⟨C,hC,hb⟩ := hu
  refine ⟨C,hC,?_⟩
  intro s k hk
  rw [← Real.norm_eq_abs]
  rcases hk with rfl|rfl
  · exact (hb s).1
  exact (hb s).2.1

lemma direction_value (s : Moment h a) (hk : s.active k) :
    direction s k = vary (fastMap ip.rp.fc) k (point ip k (s.slow k)) := by
  have hv := domain_hist (point_mem (s.root hk).toRootField)
  obtain ⟨_,_,hf⟩ := surface_control ip.rp.fc.fb.hL ip.rp.fc.fb.gp
  exact (vary_eq (f := fastMap ip.rp.fc) (n := k) (a := s.coord k)
    ((hf k _ hv).diff (by decide))).symm

lemma direction_regular (ha : Slice H a) : regular (h := h) (a := a) direction := by
  intro j
  induction j with
  | zero =>
    refine ⟨5/4,by norm_num,?_⟩
    intro s k hk
    exact sob_zero.mpr (norm_deriv_graphU_a_le' ip.rp.fc.fb.hL ip.rp.fc.fb.gp k (s.coord k)
      (s.root hk).graph_radius)
  | succ j ih =>
    have hs : compared (Moment.precision (h := h) (a := a)) Moment.slope := (aligned ha).slope
    obtain ⟨C,hC,hb⟩ := hs.bound
    exact ih.lift ((ih.linear ha).sub (ih.scalar hC hb)) fun s _ hk => direction_lap s hk

lemma direction_pair (q : Aligned H a err) : Close err direction := by
  have hd := surface_control ip.rp.fc.fb.hL ip.rp.fc.fb.gp
  have hp := surface_comparison ip.rp.fc.fb.hL ip.rp.fc.fb.gp
  have hb := q.inputs.value q.power (by decide : 0 < 3) hd.vary_step
    (variation_bound hd) (hp.vary_step hd (by decide))
  exact ⟨direction_regular q.start,hb.congr (fun s => (direction_value s s.left).symm)
    (fun s => (direction_value s s.right).symm)⟩

lemma bounded.transverse (hu : bounded Y j) (ha : Slice H a) :
    bounded (fun s k => Resolvent.transverse s k (Y s k)) j := by
  obtain ⟨C,hC,hb⟩ := hu
  have ht (s : Moment h a) {k} (hk : s.active k) : |avg (Y s k)| ≤ C :=
    (average_le _).trans (hb s hk).norm
  exact bounded.sub (Y := Y) ⟨C,hC,hb⟩ ((direction_regular ha j).scalar (g₁ := fun s k => avg (Y s k)) hC ht)

lemma Close.transverse (hu : Close err Y) (q : Aligned H a err) :
    Close err (fun s k => Resolvent.transverse s k (Y s k)) :=
  hu.sub ((direction_pair q).smul hu.average)

lemma regular.repeat_full (hu : regular Y) (q : Aligned H a err) :
    Close err (fun s _ => Y s 0) := by
  have hb : regular (fun (s : Moment h a) (_ : ℕ) => Y s 0) := by
    intro j
    obtain ⟨C,hC,hb⟩ := hu j
    exact ⟨C,hC,fun s _ _ => hb s s.right⟩
  exact hb.both one_pos fun s => by rw [sub_self,norm_zero,one_mul]; exact (q.positive s).le

end FoldExit.Resolvent
