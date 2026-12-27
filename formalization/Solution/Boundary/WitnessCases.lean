module

public import Solution.Boundary.WeightGerms

@[expose] public section

/-! # The fast witness and the remaining slow case -/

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

lemma coupling_at_two (hr : Entry.RegularPoint p B.b)
    (hi : index p B = some d) (hd : 0 < d) : ¬ excluded p B 2 := by
  intro he
  have hc := (Entry.du_smooth (Entry.du_smooth
    (Entry.fast_smooth hr.smooth.self_of_nhds))).continuousAt
  have hn := hc.eventually (eventually_ne_nhds hr.strict.ne')
  apply Entry.slow_active hr hi hd
  filter_upwards [he,hn] with x hx hn'
  exact (mul_eq_zero.mp hx.2).resolve_left hn'

theorem fast_witness (ha : admissible p) (J : Upper.Context h) (hw : B.δ < W.radius)
    (hy : dy p.f (state p B) ≠ 0) (hi : index p B = some d) (hd : 0 < d) :
    PositiveIndex.Witness h d true := by
  by_contra hn
  exact coupling_at_two J.reg hi hd (failure_excludes ha J hw hy hn)

theorem second_witness (ha : admissible p) (J : Upper.Context h) (hw : B.δ < W.radius)
    (hy : dy p.f (state p B) ≠ 0) (hi : index p B = some 2) :
    PositiveIndex.Witness h 2 false := by
  by_contra hn
  exact coupling_at_two J.reg hi (by decide) (failure_excludes ha J hw hy hn)

structure Separate (p : Model) (B : Box) (d : ℕ) : Prop where
  index_eq : index p B = some d
  low : d < 2
  fast : active p B (testD d (Entry.fast p))
  coupled : active p B (du (Entry.slow p))
  vanishing : excluded p B d
  affine : ∀ᶠ x in 𝓝 (Entry.point p B.b), dv (dv (Entry.slow p)) x = 0

lemma separate_of_failure (ha : admissible p) (J : Upper.Context h) (hw : B.δ < W.radius)
    (hy : dy p.f (state p B) ≠ 0) (hi : index p B = some d)
    (hn : ¬ PositiveIndex.Witness h d false) : Separate p B d := by
  have he : excluded p B d := failure_excludes ha J hw hy hn
  have h₂ : d ≠ 2 := by
    rintro rfl
    exact coupling_at_two J.reg hi (by decide) he
  have hr := (Entry.first_success hi).1
  have hf := hr.resolve_left fun hh => hh (he.mono fun _ hx => hx.1)
  refine ⟨hi,by have := Entry.index_lt_three hi; omega,hf.1,hf.2,he,?_⟩
  rcases d.eq_zero_or_pos with rfl|hd
  · exact he.mono fun _ hx => hx.1
  exact (Entry.lower_tests J.reg hi hd).mono fun _ hx => hx.2

theorem both_of_overlap (ha : admissible p) (J : Upper.Context h) (H : Expansion.Segments h)
    (hw : B.δ < W.radius) (hy : dy p.f (state p B) ≠ 0) (hi : I.idx = some d)
    (hs : ¬ Separate p B d) : Probe.Both h W d := by
  apply PositiveIndex.from_witness J H hw hi
  have he := J.idx.trans hi
  intro fast hf
  cases fast
  · exact Classical.byContradiction fun hn => hs (separate_of_failure ha J hw hy he hn)
  exact fast_witness ha J hw hy he (hf rfl)

end FoldExit.Boundary
