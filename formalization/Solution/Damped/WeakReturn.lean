module

public import Solution.Damped.WeakSource

@[expose] public section

/-! # A uniform weak estimate for the slow field after removing the initial heat wave -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Damped
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
open FoldExit.LocalFlow FoldExit.Tails FoldExit.Dual FoldExit.Leakage
open FoldExit.Span FoldExit.Shift FoldExit.Sensitivity FoldExit.Injection
open FoldExit.Deep FoldExit.Kick FoldExit.Kernel FoldExit.Convolution MeasureTheory
variable {p : Model} {B : Box} {m : Family} {x y : Input} {k n j d i : ℕ}
  {a t s c C K E b θ ε L A M T γ σ δ τ α : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {J : Upper.Context h} {W : Sensitivity.Domain ip B m} {r : Run}
  {u v w z u₀ v₀ : X} {U V f g : ℝ → X} {R S : ℝ → ℝ}
  {e l h₁ : ℕ → ℝ} {ys : ℕ → Input} {N : ℕ → ℕ} {fast : Bool}
  {F G : ℕ → ℝ → X} {a₁ b₁ : ℝ → ℝ → X →L[ℝ] X}
  {P₁ P₂ : ℕ → ℝ → X →L[ℝ] X}
variable {D : Trial p ε T w}
  {tr : ∀ i, Trial p (e i) (τ/e i) w}
variable {err : ℕ → ℝ → ℝ}
open FoldExit.Probe
open FoldExit.Separation hiding mass
variable {R₁ : Linearized W (down p x.2)}
variable {hl : 0 < p.L}
open FoldExit.Coupling FoldExit.FirstVariation FoldExit.SmoothInput
variable {φ : Reaction} {lam : Option ℝ} {r₀ : ℝ} {ts : ℕ → ℝ}
variable {φ₀ : ℕ → ℕ}
open FoldExit.Background
variable {ψ : Reaction} {Z : X →L[ℝ] X}
open FoldExit.Principal
variable {z₀ : ℝ × ℝ} {u' v' ξ η : X}
variable {w' : X} {c₀ : ℝ}
open FoldExit.Expansion

lemma WeakBound.linked (H : WeakBound h x y ε T L R) (hz : boundsHeat p x y 3 ε T S) :
    Linked p 3 ε T (dissipation p B.b) L (initialU p x y)
      (Injection.du m x y ε) (Injection.dv m x y ε) (df p m x y ε)
      R (fun t => S t + mass ε T R) := by
  have hv := (Regularize.actual_mild H.live).2
  have he := H.live.param.1
  refine ⟨he,hv.2.1,H.regular,hz.1.plus
    ⟨continuousOn_const,fun _ _ => mass_nn he.le H.live.time H.regular⟩,H.driven,?_⟩
  intro t ht
  rw [mild_advance he.le ht hv,map_add]
  have hh := (le_add_of_nonneg_left (norm_nonneg _)).trans (hz.2 t ht)
  refine (norm_add_le _ _).trans ((add_le_add hh (H.advance ht)).trans_eq ?_)
  rw [sizeSum]
  ring

def returnCost (A L : ℝ) := L * (2 * (A + (A*L+1))) + 1

lemma returnCost_pos (ha : 0 < A) (hl : 0 < L) : 0 < returnCost A L := by
  unfold returnCost; positivity

lemma WeakBound.slow_return (H : WeakBound h x y ε T L R) (hz : boundsHeat p x y 3 ε T S)
    (hu : initialU p x y = 0) (hn : Cut p L i)
    (hs : ε*T * feedback (Deep.gain p i 3 (dissipation p B.b)) L ≤ 1/2) (ht : t ∈ Icc 0 T) :
    ‖lower p 3 (Injection.dv m x y ε t - heat p (ε*t) (initialV p x y))‖ ≤
      returnCost (Deep.gain p i 3 (dissipation p B.b)) L * (mass ε T S + mass ε T R) := by
  let A := Deep.gain p i 3 (dissipation p B.b)
  have ha : 0 < A := gain_positive _ _ _ h.W.slope
  have hl := H.lip
  have he := H.live.param.1.le
  have hr := mass_nn he H.live.time H.regular
  have hm := mass_nn he H.live.time hz.1
  have hh := (H.linked hz).integral hn hs
  rw [Deep.budget,hu,map_zero,norm_zero,mul_zero,zero_add,mass_offset H.live.time _ _ hz.1] at hh
  have hw := mul_le_of_le_one_left hr (H.live.width.trans h.width.one)
  rw [mild_advance he ht (Regularize.actual_mild H.live).2,add_sub_cancel_left]
  refine (H.advance ht).trans ((add_le_add (mul_le_mul_of_nonneg_left hh hl.le) le_rfl).trans ?_)
  apply le_trans (b:=L * (2 * (A*(mass ε T S+mass ε T R) +
    (A*L+1)*(mass ε T S+mass ε T R))) + (mass ε T S+mass ε T R))
  · have hh' : mass ε T R ≤ mass ε T S + mass ε T R := le_add_of_nonneg_left hm
    change L * (2 * (A * mass ε T R + (A * L + 1) * _)) + mass ε T R ≤ _
    gcongr
  unfold returnCost A
  exact le_of_eq (by ring)

end FoldExit.Damped
