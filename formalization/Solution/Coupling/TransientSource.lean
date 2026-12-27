module

public import Solution.Kernel.SampleMass

@[expose] public section

/-! # The slow evolution contributed by the two concentrated sources -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Coupling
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

structure Layer (p : Model) where
  flow : ℝ → X
  drive : ℝ → X
  deposit : ℝ → X

structure Admissible (P : Layer p) (T : ℝ) : Prop where
  fast : mild p 0 1 0 (Icc 0 T) 0 P.drive P.flow
  drive : Continuous P.drive
  deposit : Continuous P.deposit

def layer (p : Model) (B₁ B₂ : ℝ → X →L[ℝ] X) (ε a : ℝ) (f g : ℝ → X) : Layer p :=
  let F := concentrate ε a f
  let Y := impulseFlow p B₁ F
  ⟨Y,fun t => B₁ t (Y t) + F t,mixed p B₁ B₂ ε a f g⟩

lemma sampled_layer {B₁ B₂ : ℝ → X →L[ℝ] X}
    (ha : Kernel.Stable γ B₁) (hb : Observer K B₂) (p : Model)
    (ε a T : ℝ) (hf : Continuous f) (hg : Continuous g) :
    Admissible (layer p B₁ B₂ ε a f g) T := by
  have hF := continuous_concentrate hf ε a
  exact ⟨ha.flow_mild p hF T,(ha.cont.clm_apply (ha.continuous_flow p hF)).add hF,
    mixed_cont ha hb p ε a hf hg⟩

def gap (P : Layer p) (ε : ℝ) (w : X) (t : ℝ) :=
  ‖advance p ε P.deposit t - heat p (ε*t) w‖

lemma Admissible.gap {P : Layer p} (ha : Admissible P T) (ht : 0 ≤ T) (he : 0 < ε) (w : X) :
    Majorant T (gap P ε w) := by
  have hc := (continuousOn_duhamel p he.le ht ha.deposit.continuousOn).const_smul ε
  have hh := (continuousOn_heat p w).comp (continuousOn_const.mul continuousOn_id)
    (show MapsTo (fun s => ε*s) (Icc 0 T) (Ici 0) from fun _ ht => mul_nonneg he.le ht.1)
  exact ⟨(hc.sub hh).norm,fun _ _ => norm_nonneg _⟩

end FoldExit.Coupling
