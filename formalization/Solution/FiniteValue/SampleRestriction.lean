module

public import Solution.Resolvent.DriveComparison

@[expose] public section

/-! # Restriction of contact estimates to the matched trajectories -/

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

variable {ι ι' D : Type} [NormedAddCommGroup D] {r : ι → ℝ} {e : ι' → ℝ}
  {u v : ι → D} {g : ι → X}

lemma restrict_pair (hu : paired r u v) (j : ι' → ι)
    (hC : 0 < C) (he : ∀ i, r (j i) ≤ C*e i) :
    paired e (fun i => u (j i)) (fun i => v (j i)) := by
  obtain ⟨L,hL,hb⟩ := hu
  refine pair_of hL (fun i => ⟨(hb (j i)).1,(hb (j i)).2.1⟩) (mul_pos hL hC) ?_
  intro i
  rw [mul_assoc]
  exact (hb (j i)).2.2.trans (mul_le_mul_of_nonneg_left (he i) hL.le)

lemma restrict_regular (hu : regularFamily p g) (j : ι' → ι) :
    regularFamily p (fun i => g (j i)) := by
  intro k
  obtain ⟨A,hA,hb⟩ := hu k
  exact ⟨A,hA,fun i => hb (j i)⟩

structure Clocks (h : Setup ip B m E b θ I) where
  C : ℝ
  pos : 0 < C
  tail : ∀ N > 0, tailEstimate p B m E univ (p.h-1) 2 N C

lemma clocks_exist (h : Setup ip B m E b θ I) : Nonempty (Clocks h) := by
  obtain ⟨C,hc,hb⟩ := bounded_clocks h.H h.smooth 2
  exact ⟨⟨C,hc,hb⟩⟩

abbrev Clocks.sample (d : Clocks h) (i : Trial h) : Sample h (p.h+1) :=
  ⟨i.n,i.x,univ,d.C,i.large,d.pos.le,d.tail _ (by have := i.large.two; omega),
    ⟨trivial,i.member⟩,i.near⟩

lemma Clocks.compare (d : Clocks h) {u v : Sample h (p.h+1) → D}
    (hu : paired Sample.scale u v) :
    paired Trial.precision (fun i => u (d.sample i)) (fun i => v (d.sample i)) :=
  restrict_pair hu d.sample (add_pos d.pos one_pos) (fun i => fine_amplitude p i.n I d.pos.le)

abbrev residue (i : Trial h) (k : ℕ) := contactResidue p k (m.graph k) (i.z k)

lemma residue_comparison (F : Upper.Context h) :
    paired Trial.precision (fun i : Trial h => residue i i.n) (fun i => residue i 0) ∧
    regularFamily p (fun i : Trial h => residue i 0) := by
  obtain ⟨d⟩ := clocks_exist h
  have hk := (sample_constants h F.box.path (p.h+1)).1
  have hm := ((positivePair.constant hk.bounds.nn (by norm_num : (0:ℝ) < 4)).mul hk).inv
  obtain ⟨hp,hr⟩ := sample_slope h F.op (p.h+1)
  unfold residue
  rw [h.H.graph]
  exact ⟨d.compare (hm.smul hp),restrict_regular (hr.smul hm) d.sample⟩

end FoldExit.FiniteValue
