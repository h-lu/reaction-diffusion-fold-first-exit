module

public import Solution.Quadrature.TimeQuadrature

@[expose] public section

/-! # Graph values and tangents on moving input families -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Quadrature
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
open FoldExit.FiniteValue
variable {d₀ : RangeData h}
variable {z : Contact} {ι : Type} {D' : Type} [NormedAddCommGroup D']
  {U₁ U₂ : Test d₀ → X}
variable {s₀ : ι → ℝ} {V₁ V₂ Y₁ Y₂ : ι → X} {c₁ c₂ : ι → ℝ} {rank : ι → ℕ}
open FoldExit.ExitData FoldExit.AiryPole
open FoldExit.PoleData
variable {D₁ D₂ : ℝ → ℝ}
variable {J : Bounds d₀}
variable {W₀ : Type} [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
  {f₁ f₂ : ℝ → W₀}

lemma graph_pair {f : ℕ → ℝ × X → X}
    (hL : 0 < p.L) (hi : Inputs gp s₀ c₁ c₂ V₁ V₂) (hs : CoeffError.floor p rank s₀ l)
    (hk : 0 < k) (hj : controlled gp f k) (h₀ : based gp f) (hp : precise gp f)
    (hv : ∀ n a (v : X), ‖v‖ < gp.R_g → proj n (f n (a,v)) = f n (a,v)) :
    SmoothPair p s₀ (fun i => f (rank i) (c₁ i,V₁ i)) (fun i => f 0 (c₂ i,V₂ i)) := by
  have hh := hi.value hs hk hj h₀ hp
  obtain ⟨C,hC,hb⟩ := hh
  refine ⟨⟨C,hC,hb⟩,decay_of_approximation hL hC.le (fun i => (hb i).2.1) ?_⟩
  intro j
  obtain ⟨m,hm⟩ := hp j
  obtain ⟨A,hA,ha⟩ := hi.full m
  obtain ⟨M,hM,hb⟩ := hm A (zero_le_one.trans hA)
  refine ⟨M,hM,?_⟩
  intro i n
  have hd : ‖V₂ i‖ ≤ gp.R_g/2 := (hi.right i).trans (by linarith only [gp.hR_pos])
  exact ⟨_,hv n _ _ (hist_mem.mp (hi.domain i).2),hb n (c₂ i,V₂ i) hd (ha i)⟩

abbrev tangentMap (fc : FoldChartParams p) (n : ℕ) (a : ℝ) (v : X) :=
  deriv (fun b => (buildChart fc n).U b v) a

lemma tangent_eq (fc : FoldChartParams p) (n : ℕ) (a : ℝ) (hv : ‖v‖ < fc.fb.gp.R_g) :
    vary (fastMap fc) n (a,v) = tangentMap fc n a v := by
  obtain ⟨_,_,hh⟩ := surface_control fc.fb.hL fc.fb.gp
  exact vary_eq (f := fastMap fc) (n := n) (a := a)
    ((hh n (a,v) (hist_mem.mpr hv)).diff (by decide))

lemma fast_pair (fc : FoldChartParams p) (hi : Inputs fc.fb.gp s₀ c₁ c₂ V₁ V₂)
    (hs : CoeffError.floor p rank s₀ l) :
    SmoothPair p s₀ (fun i => (buildChart fc (rank i)).U (c₁ i) (V₁ i))
      (fun i => (buildChart fc 0).U (c₂ i) (V₂ i)) :=
  graph_pair fc.fb.hL hi hs (by decide : 0 < 4) (surface_control fc.fb.hL fc.fb.gp)
    (fast_bound fc.fb.hL fc.fb.gp) (surface_comparison fc.fb.hL fc.fb.gp)
    (fun n a _ hv => proj_graphU fc.fb.hL fc.fb.gp n a hv)

lemma tangent_projected (fc : FoldChartParams p) (n : ℕ) (a : ℝ) (v : X) (hv : ‖v‖ < fc.fb.gp.R_g) :
      proj n (vary (fastMap fc) n (a,v)) = vary (fastMap fc) n (a,v) := by
    have h₁ := tangent_eq fc n a hv
    have h₂ : proj n (tangentMap fc n a v) = tangentMap fc n a v := by
      change proj n (deriv (fun b => graphU p fc.fb.hL fc.fb.gp n b v) a) =
        deriv (fun b => graphU p fc.fb.hL fc.fb.gp n b v) a
      exact proj_deriv_graphU_a fc.fb.hL fc.fb.gp n a hv
    exact (congrArg (proj n) h₁).trans (h₂.trans h₁.symm)

lemma tangent_pair (fc : FoldChartParams p) (hi : Inputs fc.fb.gp s₀ c₁ c₂ V₁ V₂)
    (hs : CoeffError.floor p rank s₀ l) :
    SmoothPair p s₀ (fun i => tangentMap fc (rank i) (c₁ i) (V₁ i))
      (fun i => tangentMap fc 0 (c₂ i) (V₂ i)) := by
  have hb : controlled fc.fb.gp (fastMap fc) 4 := surface_control fc.fb.hL fc.fb.gp
  have hp : precise fc.fb.gp (fastMap fc) := surface_comparison fc.fb.hL fc.fb.gp
  have ht := graph_pair (f := vary (fastMap fc)) fc.fb.hL hi hs (by decide : 0 < 3) hb.vary_step
    (variation_bound hb) (hp.vary_step hb (by decide)) (tangent_projected fc)
  exact ht.congr (fun i => tangent_eq fc (rank i) (c₁ i) (v := V₁ i) ((hi.left i).trans_lt (by linarith only [fc.fb.gp.hR_pos])))
    (fun i => tangent_eq fc 0 (c₂ i) (v := V₂ i) ((hi.right i).trans_lt (by linarith only [fc.fb.gp.hR_pos])))

end FoldExit.Quadrature
