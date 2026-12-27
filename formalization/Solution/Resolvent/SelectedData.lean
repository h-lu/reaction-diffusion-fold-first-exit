module

public import Solution.Resolvent.SegmentDifference

@[expose] public section

/-! # Witnesses of the selected coefficients and their translated first variations -/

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

structure Components where
  frozen : ℝ → X
  P : ℝ → X
  star : X
  pole : ℝ
  bound : ℝ
  response : ℝ → ℝ → X

def Components.valid (c : Components) (ip : IncomingParams p) (B : Box) (m : Family)
    (n : ℕ) (x : Input) (v : Exit) :=
  let z := contact p n m x
  let g := buildChart ip.rp.fc n
  FirstCorrection ip m n x c.frozen c.P c.star ∧
    (ScalarData.ofContact ip.rp.fc n z c.star).bounded c.bound ∧
    (ScalarData.ofContact ip.rp.fc n z c.star).poleLimit c.pole ∧
    v = exitThird p n g z B c.star c.pole c.response

structure Selection (_h : Setup ip B m E b θ I) (f : ℕ → Input → Exit) where
  item : ℕ → Input → Components
  spec : ∀ n, ∀ x ∈ ball p B, (item n x).valid ip B m n x (f n x)

lemma selection_exists (h : Setup ip B m E b θ I)
    (hf : ∀ n, ∀ x ∈ ball p B, selected ip B m n x (f n x)) :
    Nonempty (Selection h f) := by
  have hh (n) (x) : ∃ c : Components, x ∈ ball p B → c.valid ip B m n x (f n x) := by
    by_cases hx : x ∈ ball p B
    · obtain ⟨y,P,w,T,K,Z,hv⟩ := hf n x hx
      exact ⟨⟨y,P,w,T,K,Z⟩,fun _ => hv⟩
    exact ⟨⟨0,0,0,0,0,0⟩,fun h' => (hx h').elim⟩
  choose c hc using hh
  exact ⟨⟨c,hc⟩⟩

abbrev Selection.path (q : Selection h f) (i : Trial h) (k : ℕ) :=
  alignedPath i k (q.item k i.x).P

abbrev Selection.forcing (q : Selection h f) (i : Trial h) (k : ℕ) :=
  alignedDrive i k (q.item k i.x).P

structure Ready (H : Patch h) (a : ℝ) (i : Trial h) : Prop where
  start : Slice H a
  small : tiny p B.b H.d i.x
  early : ∀ {k}, i.active k → i.atRank k a ≤ H.d

lemma Ready.variation (r : Ready H a i) (q : Selection h f) (k : ℕ) :
    let c := q.item k i.x
    Variation H k i.x c.frozen c.P c.star :=
  ⟨i.member,r.small,(q.spec k _ i.member).1⟩

lemma Ready.segment (r : Ready H a i) (q : Selection h f) (hk : i.active k) :
    Segment H a i k (q.item k i.x).P :=
  ⟨r.start,hk,r.early hk,_,_,r.variation q k⟩

lemma ready_of_scale (ha : Slice H a) :
    ∃ K > (0:ℝ), ∀ i : Trial h, tiny p B.b H.d i.x →
      a+K*Correction.scale p i.n ≤ H.d → Ready H a i := by
  obtain ⟨K,hK,hb⟩ := contact_bound h
  refine ⟨K,hK,?_⟩
  intro i hx ht
  refine ⟨ha,hx,?_⟩
  intro k hk
  obtain ⟨hl,hr⟩ := match_offsets (a := a) (hb i.large i.x i.member i.near)
  rcases hk with rfl|rfl
  · exact hl.2.trans ht
  exact hr.2.trans ht

end FoldExit.Resolvent
