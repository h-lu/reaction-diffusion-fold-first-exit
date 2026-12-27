module

public import Solution.Remaining.ContactClock

public section

/-! # High spatial norms and Lipschitz dependence on reduced time -/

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

lemma regular_path (ha : Slice H a) (j : ℕ) :
    ∃ A > (0:ℝ), ∀ (i : Trial h) k, ∀ t ∈ Icc a (i.z k).T,
      Fields p j (fastPath ip m k i.x t) ((i.z k).path t) A := by
  obtain ⟨A,hA,hb⟩ := reduced_regularity h.H h.smooth ⟨ha.pos,ha.width.one⟩
    (ha.start.trans h.time.2) j
  exact ⟨A,hA,fun i k t ht => hb k _ i.member t ⟨ha.pos.le.trans ht.1,ht.2⟩ ht.1⟩

lemma force_regular (ha : Slice H a) (j : ℕ) :
    ∃ A > (0:ℝ), ∀ (i : Trial h) k, ∀ t ∈ Icc a (i.z k).T,
      Sob p j (redForce ip m k i.x t) A := by
  obtain ⟨A,hA,hb⟩ := regular_path ha j
  obtain ⟨M,hM,hs⟩ := h.W.region.source j
  refine ⟨M*(1+A),by positivity,?_⟩
  intro i k t ht
  have hr := (input_red h.H k i.member).field t ⟨ha.pos.le.trans ht.1,ht.2⟩
  exact (hs k (show |(0:ℝ)| ≤ h.R by rw [abs_zero]; exact h.W.region.pos.le)
    hr.graph.le hr.small.le (hb i k t ht)).slow

lemma path_elapsed (ha : Slice H a) (j : ℕ) :
    ∃ K > (0:ℝ), ∀ (i : Trial h) k, ∀ s ≥ a, ∀ t ∈ Icc s (i.z k).T,
      Sob p j ((i.z k).path t-(i.z k).path s) (K*(t-s)) := by
  obtain ⟨A,hA,hb⟩ := regular_path ha (j+2)
  obtain ⟨M,hM,hs⟩ := force_regular ha j
  refine ⟨1*A+M,by positivity,?_⟩
  intro i k s hs' t ht
  have hm := (input_red h.H k i.member).red.2.1
  exact mild_elapsed (mild_restrict_right zero_le_one (ha.pos.le.trans hs') ht.1
    (mild_mono hm (Icc_subset_Icc_right ht.2))) zero_le_one ht.1
    (hb i k s ⟨hs',ht.1.trans ht.2⟩).slow (fun r hr => hs i k r ⟨hs'.trans hr.1,hr.2.trans ht.2⟩)

lemma common_gap (ha : Slice H a) (j : ℕ) :
    ∃ K > (0:ℝ), ∀ (i : Trial h), ∀ t ∈ Icc a i.finish,
      Sob p j ((i.z 0).path t-(i.z i.n).path t) (K*i.precision) := by
  obtain ⟨A,hA,hb⟩ := bounded_clocks h.H h.smooth 2
  obtain ⟨K,hK,he⟩ := reduced_common h.W h.H h.hh h.heR h.smooth ha.width j (p.h+1)
  refine ⟨K*(A+1),by positivity,?_⟩
  intro i t ht
  have hn := i.large.two
  rw [mul_assoc]
  exact (he i.large hA.le (hb i.n (by omega)) i.x ⟨trivial,i.member⟩
    (tiny_mono i.near h.shrink) t ht).mono
      (mul_le_mul_of_nonneg_left (fine_amplitude p i.n I hA.le) hK.le)

theorem path_gap (ha : Slice H a) (j : ℕ) :
    ∃ K > (0:ℝ), ∀ (i : Trial h), ∀ t ∈ Icc a i.finish,
      Sob p j (i.path 0 t-i.path i.n t) (K*i.precision) := by
  obtain ⟨A,hA,hb⟩ := trial_data h 0
  obtain ⟨L,hL,hv⟩ := path_elapsed ha j
  obtain ⟨K,hK,he⟩ := common_gap ha j
  refine ⟨L*A+L*A+K,by positivity,?_⟩
  intro i t ht
  obtain ⟨h₁,h₂⟩ := match_offsets (a := t) (hb i).time
  have hh (k : ℕ) (hk : i.active k) (hx : i.atRank k t ∈ Icc t (t+A*i.precision)) :
      Sob p j (i.path k t-(i.z k).path t) (L*A*i.precision) := by
    rw [mul_assoc]
    exact (hv i k t ht.1 _ ⟨hx.1,(i.in_range hk ht).2⟩).mono
      (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hx.2) hL.le)
  have hu := sob_add (sob_sub (hh 0 (Or.inr rfl) h₂) (hh i.n (Or.inl rfl) h₁)) (he i t ht)
  rw [show i.path 0 t-(i.z 0).path t-(i.path i.n t-(i.z i.n).path t)+
    ((i.z 0).path t-(i.z i.n).path t) = i.path 0 t-i.path i.n t by abel,← add_mul,← add_mul] at hu
  exact hu

end FoldExit.Remaining
