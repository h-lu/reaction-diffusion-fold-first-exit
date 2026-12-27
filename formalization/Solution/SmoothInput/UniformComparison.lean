module

public import Solution.SmoothInput.RelativePatches

@[expose] public section

/-! # Comparisons simultaneously over the positive parameter interval -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.SmoothInput
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Sensitivity FoldExit.Sampling FoldExit.Separation
variable {W : Domain ip B m} {J : Upper.Context h} {lam : Option ℝ} {hl : 0 < p.L}
  {z z' : ℕ → X} {uₙ : ℕ → X} {T M E' σ : ℝ} {R : ℕ → X → ℝ → Exit}
variable {U : Set X} {F : ℕ → X → ℝ → Exit}

variable {f f' f'' : ℝ → Exit}

def close (E : ℝ) (f g : ℝ → Exit) (δ : ℝ) :=
  ∀ s ∈ Ioo 0 E, dist (f s) (g s) ≤ δ

lemma close.symm (hf : close E f f' δ) : close E f' f δ :=
  fun s hs => (dist_comm _ _).trans_le (hf s hs)

lemma close.add (hf : close E f f' δ) (hg : close E f' f'' r) :
    close E f f'' (δ+r) :=
  fun s hs => (_root_.dist_triangle _ _ _).trans (add_le_add (hf s hs) (hg s hs))

lemma close.enlarge (hf : close E f f' δ) (he : δ ≤ r) : close E f f' r :=
  fun s hs => (hf s hs).trans he

def stableAt (b E : ℝ) (U : Set X) (f : X → ℝ → Exit) (v : X) :=
  ∀ δ > (0:ℝ), ∀ᶠ w in 𝓝 v, w ∈ U → avg w = b → close E (f w) (f v) δ

def energy (p : Model) (n : ℕ) (v : X) := FoldExit.omega p n (down p v)

def benchmark (p : Model) (b E : ℝ) (U : Set X) (F R : ℕ → X → ℝ → Exit) (v : X) :=
  (∀ᶠ i in atTop, ∀ u ∈ U, avg u = b → stableAt b E U (R i) u) ∧
  ∃ α > (0:ℝ), ∀ᶠ H in atTop, ∀ δ > (0:ℝ), ∀ᶠ i in atTop, ∀ᶠ n in atTop,
    close E (F n (v+wave p H n 1 α)) (R i v) δ

structure Tests (p : Model) (b E : ℝ) (U : Set X) (F R : ℕ → X → ℝ → Exit) : Prop where
  length : 0 < p.L
  order : 1 ≤ p.h
  area : IsOpen U
  stability : ∀ v ∈ U, avg v = b → ∀ n, 0 < energy p n v → stableAt b E U (F n) v
  polynomial : ∀ v ∈ U, avg v = b → finiteInput (flat 0,v) → benchmark p b E U F R v

def tested (p : Model) (E : ℝ) (F R : ℕ → X → ℝ → Exit) (k : ℕ) (δ : ℝ) (v : X) :=
  ∃ n ≥ k, 0 < n ∧ 0 < energy p n v ∧ ∃ i ≥ k, close E (F n v) (R i v) δ

lemma Tests.persist (A : Tests p b E U F R) (hd : 0 < δ)
    {y : ↥(arena p b U)} (hn : k ≤ n) (h₀ : 0 < n) (he : 0 < energy p n (point y))
    (hi : k ≤ i) (hs : stableAt b E U (R i) (point y))
    (hc : close E (F n (point y)) (R i (point y)) (δ/2)) :
    y ∈ interior {u : ↥(arena p b U) | tested p E F R k δ (point u)} := by
  have hu := A.stability _ y.property y.val.property.1 n he
  have ht := (point_continuous p b U).tendsto y
  have hv : Continuous (energy p n) := continuous_omega A.order n
  have hd' : 0 < δ/4 := by positivity
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [ht.eventually (hu _ hd'),ht.eventually (hs _ hd'),
    ((hv.tendsto _).comp ht).eventually (lt_mem_nhds he)] with u hu' hs' he'
  exact ⟨n,hn,h₀,he',i,hi,(((hu' u.property u.val.property.1).add hc).add
    (hs' u.property u.val.property.1).symm).enlarge (by linarith)⟩

end FoldExit.SmoothInput
