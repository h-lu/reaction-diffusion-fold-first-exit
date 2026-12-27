module

public import Solution.Alignment.AdvanceArc

@[expose] public section

/-! # Inverse of the mean on the closed rising interval -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Alignment
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.Recovery FoldExit.ReducedError FoldExit.CoeffError
variable {p : Model} {ip : IncomingParams p} {fc : FoldChartParams p} {gp : GraphParams p}
  {k i j n N l : ℕ} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E θ t s T e σ L D₀ : ℝ} {x : Input} {w y v u : X} {z z' : Contact}
  {r r' : Run} {h : Setup ip B m E b θ I} {H : OperatorWindow ip}
variable {Y : ℝ} {u' v' V W : X}
variable {D : LagBall ip} {S : StripData ip D B.b} {J : LagRates} {q₀ : ℝ}
variable {P : Transport.Paths h l e σ}
open FoldExit.Transport FoldExit.AiryPole FoldExit.AiryAsymp
variable {G₀ : SpatialWindow ip} {a U D₁ δ ξ τ : ℝ} {q : ScalarData} {g : Chart}
open FoldExit.Crossing
variable {u₀ v₀ f g₀ Z : X} {N₀ R₀ : ℝ}
variable {o : ℝ → ℝ} {s' t' : ℝ} {m₀ : ℕ}

structure MeanInverse (r : Run) (B : Box) (s : ℝ) (o : ℝ → ℝ) : Prop where
  interval : MapsTo o (Icc (mean r s) B.ρ) (Icc s r.t)
  right : ∀ y ∈ Icc (mean r s) B.ρ, mean r (o y) = y

lemma Arc.forward (a : Arc p B n e r s δ Y) :
    MapsTo (mean r) (Icc s r.t) (Icc (mean r s) B.ρ) := by
  intro x hx
  have h := a.strict.monotoneOn
  exact ⟨h (left_mem_Icc.mpr a.time.le) hx hx.1,
    (h hx (right_mem_Icc.mpr a.time.le) hx.2).trans_eq a.hit⟩

lemma Arc.inverse (a : Arc p B n e r s δ Y) : ∃ o, MeanInverse r B s o := by
  classical
  let o := fun x => if h : x ∈ Icc (mean r s) B.ρ then (a.range h).choose else s
  have h₀ (x : ℝ) (hx : x ∈ Icc (mean r s) B.ρ) : o x ∈ Icc s r.t ∧ mean r (o x) = x := by
    simp only [o,dite_eq_left hx]
    exact (a.range hx).choose_spec
  exact ⟨o,fun x hx => (h₀ x hx).1,fun x hx => (h₀ x hx).2⟩

lemma MeanInverse.left (q : MeanInverse r B s o) (a : Arc p B n e r s δ Y) (ht : t ∈ Icc s r.t) :
    o (mean r t) = t :=
  a.strict.injOn (q.interval (a.forward ht)) ht (q.right _ (a.forward ht))

lemma MeanInverse.mono (q : MeanInverse r B s o) (a : Arc p B n e r s δ Y) :
    MonotoneOn o (Icc (mean r s) B.ρ) := by
  intro x hx y hy hh
  by_contra! h
  have he := a.strict (q.interval hy) (q.interval hx) h
  rw [q.right _ hy,q.right _ hx] at he
  exact he.not_ge hh

lemma MeanInverse.cont (q : MeanInverse r B s o) (a : Arc p B n e r s δ Y) :
    ContinuousOn o (Icc (mean r s) B.ρ) := by
  have := eta_positive a.eps
  have hp : 0 < η e^2/16 := by positivity
  let k : NNReal := ⟨(η e^2/16)⁻¹,by positivity⟩
  suffices LipschitzOnWith k o (Icc (mean r s) B.ρ) from
    this.continuousOn
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro x hx y hy
  wlog h : y ≤ x generalizing x y
  · rw [dist_comm,dist_comm x]
    exact this y hy x hx (le_of_not_ge h)
  have ho := q.mono a hy hx h
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ho),
    abs_of_nonneg (sub_nonneg.mpr h)]
  change _ ≤ (η e^2/16)⁻¹*_
  rw [le_inv_mul_iff₀ hp]
  have hg := a.gain (q.interval hy).1 (q.interval hx).2 ho
  rwa [q.right _ hx,q.right _ hy] at hg

lemma MeanInverse.deriv (q : MeanInverse r B s o) (a : Arc p B n e r s δ Y)
    (hx : T ∈ Icc (mean r s) B.ρ) :
    HasDerivWithinAt o (speedAt p n e r (o T))⁻¹ (Icc (mean r s) B.ρ) T := by
  have h₁ : Tendsto o (𝓝[Icc (mean r s) B.ρ] T) (𝓝[univ] o T) := by
    rw [nhdsWithin_univ]
    exact q.cont a T hx
  have h₂ : mean r ∘ o =ᶠ[𝓝[Icc (mean r s) B.ρ] T] id := by
    filter_upwards [self_mem_nhdsWithin] with x hy
    exact q.right x hy
  exact ((a.deriv _ (q.interval hx)).hasFDerivAt_equiv
    (a.positive (q.interval hx)).ne').hasFDerivWithinAt.of_local_left_inverse h₁ hx h₂

end FoldExit.Alignment
