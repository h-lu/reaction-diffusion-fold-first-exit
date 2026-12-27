module

public import Solution.Resolvent.TimeTranslation

public section

/-! # Uniform estimates on translated first corrections -/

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
variable {i : Trial h}

lemma Segment.projected (r : Segment H a i k P) (ht : t ∈ Ico a i.finish) :
    proj k (alignedPath i k P t) = alignedPath i k P t :=
  ((r.solution ht).2.2 t (right_mem_Icc.mpr ht.1)).1

lemma segment_initial (ha : Slice H a) (j : ℕ) :
    ∃ A > (0:ℝ), ∀ {i k P}, Segment H a i k P → Sob p j (alignedPath i k P a) A := by
  obtain ⟨A,hA,hb⟩ := ha.variation j
  refine ⟨A,hA,?_⟩
  intro i k P r
  obtain ⟨Z,w,hv⟩ := r.path
  have ht : a ≤ i.atRank k a :=
    (i.in_range r.active (left_mem_Icc.mpr (i.admissible ha).le)).1
  exact hb hv _ ⟨ha.pos.le.trans ht,r.early⟩ ht

lemma unscale_sob (ht : 0 < t) (hw : Sob p j (t • w) A) :
    Sob p j w (A*t⁻¹) := by
  have hb := sob_smul hw t⁻¹
  rwa [inv_smul_smul₀ ht.ne',abs_of_pos (inv_pos.mpr ht),mul_comm] at hb

lemma segment_operators (ha : Slice H a) (j : ℕ) :
    ∃ L > (0:ℝ), ∃ K > (0:ℝ), ∀ {i k P}, Segment H a i k P →
      ∀ x ∈ Ico a i.finish, ∀ M, Sob p j (alignedPath i k P x) M →
      Sob p j (alignedDrive i k P x) (L*(Real.sqrt (i.finish-x))⁻¹*M+K*(i.finish-x)⁻¹) := by
  obtain ⟨L,hL,hb⟩ := drift_size ha j
  obtain ⟨K,hK,he⟩ := (source_pair (aligned ha)).smooth j
  refine ⟨L,hL,K,hK,?_⟩
  intro i k P r x hx M hw
  let s : Moment h a := ⟨i,ha.pos,x,hx⟩
  exact sob_add (hb s r.active (r.projected hx) hw)
    (unscale_sob s.interval.1 (he s r.active))

lemma Segment.window (r : Segment H a i k P) (ht : t ∈ Ico a i.finish) :
    Window p k a t i.finish (alignedPath i k P) (alignedDrive i k P) := by
  refine ⟨ht,(sub_le_self _ r.start.pos.le).trans i.endpoints.2,
    r.solution ht,r.forcing ht,?_,?_⟩
  · intro j
    obtain ⟨A,_,hb⟩ := segment_initial r.start j
    exact ⟨A,hb r⟩
  intro j
  obtain ⟨L,hL,K,hK,hb⟩ := segment_operators r.start j
  exact ⟨L,hL,K,hK,fun x hx => hb r x ⟨hx.1,hx.2.trans_lt ht.2⟩⟩

theorem segment_growth (ha : Slice H a) (j : ℕ) :
    ∃ A > (0:ℝ), ∀ {i k P}, Segment H a i k P → ∀ t ∈ Ico a i.finish,
      Sob p j (alignedPath i k P t) (A*logWeight (i.finish-t)) := by
  obtain ⟨L,hL,K,hK,hb⟩ := segment_operators ha j
  obtain ⟨C,hC,hc⟩ := segment_initial ha j
  refine ⟨Real.exp (2*L)*(C+1+K),by positivity,?_⟩
  intro i k P r t ht
  exact (r.window ht).growth ip.rp.fc.fb.hL hK.le hL.le (hc r)
    fun x hx => hb r x ⟨hx.1,hx.2.trans_lt ht.2⟩

end FoldExit.Resolvent
