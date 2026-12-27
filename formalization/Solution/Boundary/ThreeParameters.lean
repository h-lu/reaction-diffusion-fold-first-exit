module

public import Solution.Boundary.TestDirections

@[expose] public section

/-! # Three mean-preserving parameters for a prescribed endpoint response -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.Boundary

set_option autoImplicit false
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry FoldExit.Incoming
open FoldExit.Observation FoldExit.Estimate FoldExit.Regularity FoldExit.Smoothing
open FoldExit.ReducedError FoldExit.Tails FoldExit.LocalFlow FoldExit.Leakage FoldExit.Sensitivity FoldExit.Kernel
open FoldExit.Coupling FoldExit.Background FoldExit.Principal FoldExit.Detection

variable {p : Model} {B D : Box} {m : Family} {x y : Input} {k n j d i : ℕ}
  {a t s c C K E b θ ε L A M T γ σ δ τ α : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {W : Sensitivity.Domain ip B m} {hl : 0 < p.L}
  {u v w z : X} {ys : ℕ → Input} {ts ss : ℕ → ℝ}
  {φ ψ : Reaction} {lam : Option ℝ} {fast : Bool} {Z Y : X →L[ℝ] X}


open FoldExit.Dual FoldExit.Stationary FoldExit.Homogeneous FoldExit.Curvature FoldExit.Density
variable {ι : Type} {l : Filter ι} {r : ι → ℝ} {vs : ι → X} {u' v' w' z' : X}

abbrev Plane := ℝ × ℝ
abbrev Params := Plane × ℝ

structure Frame (ip : IncomingParams p) (B : Box) (m : Family) (a c : ℝ) where
  first : Test ip B m
  next : Test ip B m
  last : Test ip B m
  t₁ : first.traces = (1,0,0,0,0)
  t₂ : next.traces = (0,1,0,0,0)
  t₃ : last.traces = (0,0,0,a,c)

lemma frame_exists (h : Setup ip B m E b θ I) (W : Sensitivity.Domain ip B m)
    (hy : dy p.f (state p B) ≠ 0) (a c : ℝ) : Nonempty (Frame ip B m a c) := by
  obtain ⟨x,hx⟩ := prescribe h W hy (1,0,0,0,0)
  obtain ⟨y,hy'⟩ := prescribe h W hy (0,1,0,0,0)
  obtain ⟨z,hz⟩ := prescribe h W hy (0,0,0,a,c)
  exact ⟨⟨x,y,z,hx,hy',hz⟩⟩

def combine (u v w : X) : Params →L[ℝ] X :=
  let fst := ContinuousLinearMap.fst ℝ Plane ℝ
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp fst).smulRight u +
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp fst).smulRight v +
    (ContinuousLinearMap.snd ℝ Plane ℝ).smulRight w

lemma combine_apply (u v w : X) (y : Params) :
    combine u v w y = y.1.1 • u + y.1.2 • v + y.2 • w := rfl

variable (F : Frame ip B m a c)

def Frame.raw := combine F.first.raw F.next.raw F.last.raw

def Frame.entry (y : Params) := flat B.b + F.raw y

def Frame.slow := combine (down p F.first.raw) (down p F.next.raw) (down p F.last.raw)

def Frame.lapV := combine F.first.secondV F.next.secondV F.last.secondV

lemma Frame.mean (y : Params) : avg (F.entry y) = B.b := by
  change avg (flat B.b) + (y.1.1 * avg F.first.raw + y.1.2 * avg F.next.raw +
    y.2 * avg F.last.raw) = _
  rw [F.first.mean,F.next.mean,F.last.mean,avg_flat]
  ring

lemma Frame.down (hh : 1 ≤ p.h) (y : Params) :
    FoldExit.down p (F.entry y) = flat B.b + F.slow y := by
  simp only [entry,raw,slow,combine_apply,down_add hh,down_scale hh,down_flat hh]

lemma Frame.lap (hh : 1 ≤ p.h) (y : Params) :
    FoldExit.lap p (FoldExit.down p (F.entry y)) (F.lapV y) := by
  have he : FoldExit.lap p (flat B.b) 0 := by
    intro j
    rw [flat_apply]
    split
    · subst j; simp [μ]
    simp
  rw [F.down hh]
  have hm := add_lap (smul_lap F.first.slow y.1.1) (smul_lap F.next.slow y.1.2)
  simpa only [zero_add,slow,lapV,combine_apply] using add_lap he (add_lap hm (smul_lap F.last.slow y.2))

lemma Frame.values (y : Params) :
    let e := atLeft ip.rp.fc.fb.hL
    e (fderiv ℝ (m.graph 0).lower (flat B.b) (F.slow y)) = y.1.1 ∧
      e (F.slow y) = y.1.2 ∧ e (F.lapV y) = 0 ∧
      e F.last.field = a ∧ e F.last.secondA = c := by
  have hx := F.t₁
  have hy := F.t₂
  have hz := F.t₃
  simp only [Test.traces,Prod.mk.injEq] at hx hy hz
  simp only [slow,lapV,combine_apply,map_add,map_smul,smul_eq_mul,hx.1,hx.2.1,hx.2.2.1,
    hy.1,hy.2.1,hy.2.2.1,hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.1,hz.2.2.2.2,
    mul_zero,mul_one,zero_add,add_zero,and_self]

end FoldExit.Boundary
