module

public import Solution.Boundary.FiveRows

@[expose] public section

/-! # The linear space of mean-zero boundary tests -/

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

variable {D₁ D₂ : Five}
open FoldExit.Correction

lemma add_lap (hu : lap p u u') (hv : lap p v v') : lap p (u+v) (u'+v') := by
  intro j
  simp only [lp.coeFn_add,Pi.add_apply,hu j,hv j,mul_add]

lemma smul_lap (hu : lap p u u') (a : ℝ) : lap p (a • u) (a • u') := by
  intro j
  simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,hu j]
  ring

structure Test (ip : IncomingParams p) (B : Box) (m : Family) where
  raw : X
  secondV : X
  field : X
  secondA : X
  mean : avg raw = 0
  bound : ∃ C, Sob p 6 (down p raw) C
  slow : lap p (down p raw) secondV
  response : ∀ j, field j = symbol ip B m j * Q (down p raw) j
  curvature : lap p field secondA

def Test.traces (T : Test ip B m) : Five :=
  let e := atLeft ip.rp.fc.fb.hL
  (e (fderiv ℝ (m.graph 0).lower (flat B.b) (down p T.raw)),e (down p T.raw),
    e T.secondV,e T.field,e T.secondA)

variable (hh : 1 ≤ p.h)

include hh in
lemma down_add (u v : X) : down p (u+v) = down p u + down p v := by
  simp only [← downCLM_eq_down hh,map_add]

include hh in
lemma down_scale (a : ℝ) (u : X) : down p (a • u) = a • down p u := by
  simp only [← downCLM_eq_down hh,map_smul]

def Test.sum (hh : 1 ≤ p.h) (T R : Test ip B m) : Test ip B m where
  raw := T.raw + R.raw
  secondV := T.secondV + R.secondV
  field := T.field + R.field
  secondA := T.secondA + R.secondA
  mean := by change avg T.raw + avg R.raw = 0; rw [T.mean,R.mean,add_zero]
  bound := by
    obtain ⟨_,ht⟩ := T.bound
    obtain ⟨_,hr⟩ := R.bound
    rw [down_add hh]
    exact ⟨_,sob_add ht hr⟩
  slow := by rw [down_add hh]; exact add_lap T.slow R.slow
  response := by
    intro j
    simp only [down_add hh,← QCLM_eq_Q,map_add,lp.coeFn_add,Pi.add_apply,T.response,R.response,
      mul_add]
  curvature := add_lap T.curvature R.curvature

def Test.scale (hh : 1 ≤ p.h) (a : ℝ) (T : Test ip B m) : Test ip B m where
  raw := a • T.raw
  secondV := a • T.secondV
  field := a • T.field
  secondA := a • T.secondA
  mean := by change a * avg T.raw = 0; rw [T.mean,mul_zero]
  bound := by
    obtain ⟨_,ht⟩ := T.bound
    rw [down_scale hh]
    exact ⟨_,sob_smul ht a⟩
  slow := by rw [down_scale hh]; exact smul_lap T.slow a
  response := by
    intro j
    simp only [down_scale hh,← QCLM_eq_Q,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
      T.response]
    ring
  curvature := smul_lap T.curvature a

def results (ip : IncomingParams p) (B : Box) (m : Family) (hh : 1 ≤ p.h)
    (T₀ : Test ip B m) : Submodule ℝ Five where
  carrier := Set.range (Test.traces (ip:=ip) (B:=B) (m:=m))
  add_mem' := by
    rintro _ _ ⟨T,rfl⟩ ⟨R,rfl⟩
    refine ⟨Test.sum hh T R,?_⟩
    simp [Test.traces,Test.sum,down_add hh]
  zero_mem' := by
    refine ⟨Test.scale hh 0 T₀,?_⟩
    simp [Test.traces,Test.scale,← downCLM_eq_down hh]
  smul_mem' := by
    rintro a _ ⟨T,rfl⟩
    refine ⟨Test.scale hh a T,?_⟩
    simp [Test.traces,Test.scale,down_scale hh]

end FoldExit.Boundary
