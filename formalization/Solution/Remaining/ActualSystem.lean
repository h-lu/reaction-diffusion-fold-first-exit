module

public import Solution.Remaining.PairedSlope

@[expose] public section

/-! # The coupled backward system on the translated reduced paths -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Remaining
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
variable {err : Moment h a → ℝ}

def Trial.meanGap (i : Trial h) (t : ℝ) :=
  low ip i.n (i.path i.n t) - low ip 0 (i.path 0 t)
def Trial.sqGap (i : Trial h) (t : ℝ) :=
  slope ip i.n (i.path i.n t)^2 - slope ip 0 (i.path 0 t)^2

lemma Trial.time_map (i : Trial h) (hk : i.active k) (ha : 0 < a) :
    ContinuousOn (i.atRank k) (Icc a i.finish) ∧
      MapsTo (i.atRank k) (Icc a i.finish) (Icc 0 (i.z k).T) := by
  refine ⟨(continuous_id.add continuous_const).continuousOn,?_⟩
  intro t ht
  exact Icc_subset_Icc_left ha.le (i.in_range hk ht)

lemma Trial.mean_cont (i : Trial h) (ha : 0 < a) :
    ContinuousOn i.meanGap (Icc a i.finish) := by
  have hc (k : ℕ) (hk : i.active k) : ContinuousOn
      (fun t => low ip k (i.path k t)) (Icc a i.finish) :=
    (input_red h.H k i.member).red.2.2.2.1.comp (i.time_map hk ha).1 (i.time_map hk ha).2
  exact (hc i.n (Or.inl rfl)).sub (hc 0 (Or.inr rfl))

lemma Trial.square_cont (i : Trial h) (ha : 0 < a) :
    ContinuousOn i.sqGap (Icc a i.finish) := by
  have hc (k : ℕ) (hk : i.active k) : ContinuousOn
      (fun t => slope ip k (i.path k t)) (Icc a i.finish) :=
    (slope_cont h k i.member).comp (i.time_map hk ha).1 (i.time_map hk ha).2
  exact ((hc i.n (Or.inl rfl)).pow 2).sub ((hc 0 (Or.inr rfl)).pow 2)

lemma Trial.square_zero (i : Trial h) : i.sqGap i.finish = 0 := by
  rw [sqGap,i.final,i.final]
  unfold z
  rw [slope_end h _ i.member,slope_end h _ i.member,sub_self]

lemma Trial.mean_final (i : Trial h) :
    i.meanGap i.finish = critical (buildChart ip.rp.fc i.n) (i.z i.n) -
      critical (buildChart ip.rp.fc 0) (i.z 0) := by
  rw [meanGap,i.final,i.final]
  unfold z low
  rw [(input_red h.H i.n i.member).contact_low,(input_red h.H 0 i.member).contact_low]

lemma Moment.equations (s : Moment h a) :
    HasDerivWithinAt s.trial.meanGap (s.speed s.rank-s.speed 0) (Iic s.time) s.time ∧
    HasDerivWithinAt s.trial.sqGap (s.turn s.rank-s.turn 0) (Iic s.time) s.time := by
  have hc (k : ℕ) (hk : s.active k) := mean_deriv (s.root hk) (s.motion hk).1 (s.motion hk).2.2
  have hd (k : ℕ) (hk : s.active k) := square_deriv (s.root hk) (s.motion hk).1 (s.motion hk).2.2
  exact ⟨(hc _ s.left).sub (hc _ s.right),(hd _ s.left).sub (hd _ s.right)⟩

theorem slope_system (ha : Slice H a) :
    ∃ L > (0:ℝ), ∀ i : Trial h, SlopeSystem a i.finish i.precision L i.meanGap i.sqGap := by
  obtain ⟨A,hA,hb⟩ := trial_data h 0
  obtain ⟨C,hC,hv⟩ := (initial_path ha).speed
  obtain ⟨M,hM,hm⟩ := (initial_path ha).turn
  let L := max A (max C M)
  have hp : 0 < L := hA.trans_le (le_max_left _ _)
  refine ⟨L,hp,?_⟩
  intro i
  refine ⟨(sub_le_self _ ha.pos.le).trans i.endpoints.2,fine_pos _ _,hp,
    i.mean_cont ha.pos,i.square_cont ha.pos,?_,i.square_zero,?_⟩
  · rw [i.mean_final]
    exact (hb i).mean.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (fine_pos _ _).le)
  intro t ht
  let s : Moment h a := ⟨i,ha.pos,t,Ioo_subset_Ico_self ht⟩
  have he := (initial_path ha).positive s
  refine ⟨_,_,s.equations.1,s.equations.2,?_,?_⟩
  · rw [← Real.norm_eq_abs]
    exact (hm s).2.2.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) he.le)
  exact (hv s).trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
    (add_nonneg he.le (div_nonneg (abs_nonneg _) s.interval.1.le)))

end FoldExit.Remaining
