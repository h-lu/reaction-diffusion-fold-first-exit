module

public import Solution.Remaining.AlignedRoot

@[expose] public section

/-! # Smooth families evaluated on both translated paths -/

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

def bounded (Y : Moment h a → ℕ → X) (j : ℕ) :=
  ∃ A > (0:ℝ), ∀ (s : Moment h a) {k}, s.active k → Sob p j (Y s k) A

def regular (Y : Moment h a → ℕ → X) := ∀ j, bounded Y j

def compared {E : Type} [NormedAddCommGroup E] (err : Moment h a → ℝ)
    (Y : Moment h a → ℕ → E) := paired err (fun s => Y s s.rank) (fun s => Y s 0)

structure Close (err : Moment h a → ℝ) (Y : Moment h a → ℕ → X) : Prop where
  smooth : regular Y
  pair : paired err (fun s => Y s s.rank) (fun s => Y s 0)

lemma bounded.congr (hu : bounded Y j)
    (he : ∀ (s : Moment h a) {k}, s.active k → Y s k = Y' s k) : bounded Y' j := by
  obtain ⟨A,hA,hb⟩ := hu
  exact ⟨A,hA,fun s k hk => (he s hk) ▸ hb s hk⟩

lemma bounded.add (hu : bounded Y j) (hv : bounded Y' j) :
    bounded (fun s k => Y s k+Y' s k) j := by
  obtain ⟨A,hA,hb⟩ := hu
  obtain ⟨C,hC,hv⟩ := hv
  exact ⟨A+C,add_pos hA hC,fun s k hk => sob_add (hb s hk) (hv s hk)⟩

lemma bounded.sub (hu : bounded Y j) (hv : bounded Y' j) :
    bounded (fun s k => Y s k-Y' s k) j := by
  obtain ⟨A,hA,hb⟩ := hu
  obtain ⟨C,hC,hv⟩ := hv
  exact ⟨A+C,add_pos hA hC,fun s k hk => sob_sub (hb s hk) (hv s hk)⟩

lemma bounded.scalar (hu : bounded Y j) (hc : 0 < C)
    (hb : ∀ (s : Moment h a) {k}, s.active k → |g₁ s k| ≤ C) :
    bounded (fun s k => g₁ s k • Y s k) j := by
  obtain ⟨A,hA,hu⟩ := hu
  exact ⟨C*A,mul_pos hc hA,fun s _ hk => (sob_smul (hu s hk) _).mono
    (mul_le_mul_of_nonneg_right (hb s hk) hA.le)⟩

lemma bounded.product (hu : bounded Y j) (hv : bounded Y' j) :
    bounded (fun s k => specMul p (Y s k) (Y' s k)) j := by
  obtain ⟨A,hA,hb⟩ := hu
  obtain ⟨C,hC,hv⟩ := hv
  exact ⟨_,mul_pos (mul_pos (cost_pos p j) hA) hC,fun s _ hk =>
    strong_product (Convolution.controls.of_sob (hb s hk)) ip.rp.fc.fb.hL (hv s hk)⟩

lemma bounded.project (hu : bounded Y j) :
    bounded (fun s k => proj k (Y s k)) j := by
  obtain ⟨A,hA,hb⟩ := hu
  exact ⟨A,hA,fun s k hk => sob_proj (hb s hk) k⟩

lemma bounded.lift (hu : bounded Y j) (hv : bounded Y' j)
    (he : ∀ (s : Moment h a) {k}, s.active k → lap p (Y s k) (-Y' s k)) :
    bounded Y (j+1) := by
  obtain ⟨A,hA,hb⟩ := hu
  obtain ⟨C,hC,hv⟩ := hv
  exact ⟨A+C,add_pos hA hC,fun s _ hk =>
    (lap_gain (he s hk) (hb s hk) (hv s hk)).drop (Nat.le_succ _)⟩

lemma regular.norm (hu : regular Y) :
    ∃ C > (0:ℝ), ∀ (s : Moment h a) {k}, s.active k → ‖Y s k‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := hu 0
  exact ⟨C,hC,fun s _ hk => (hb s hk).norm⟩

lemma regular.both (hu : regular Y) (hc : 0 < C)
    (hb : ∀ s, ‖Y s s.rank-Y s 0‖ ≤ C*err s) : Close err Y := by
  obtain ⟨A,hA,hn⟩ := hu.norm
  exact ⟨hu,pair_of hA (fun s => ⟨hn s s.left,hn s s.right⟩) hc hb⟩

end FoldExit.Resolvent
