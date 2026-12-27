module

public import Solution.Profiles.TraceRank

@[expose] public section

/-! # Local openness of the two physical evaluations at nearby points -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.Profiles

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

open FoldExit.Boundary FoldExit.ArcTest
variable {q₀ : Plane} {u₀ v₀ : ℝ} {ψ₀ : ℝ → ℝ}


def evaluate (hl : 0 < p.L) (ht : t ∈ domK p) : X →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ (M:=ℝ) (⟨t,ht⟩ : domK p)).comp (valueCLM p hl)

variable (F : Boundary.Frame ip B m a c)


lemma near_rank (h : Setup ip B m E b θ I) (W : Sensitivity.Domain ip B m)
    (ht : t ∈ domK p) (hd : determinant (rows F t (flat B.b)) ≠ 0) :
    ∀ᶠ v in nearMean B.b, determinant (rows F t (down p v)) ≠ 0 := by
  have hv := Density.down_limit (p:=p) h.hh (show Tendsto id (nearMean B.b) (nearMean B.b) from tendsto_id)
  have hc := ((root_regular h W).continuousAt_fderiv (by norm_num)).tendsto.comp hv
  have hu (y : Plane) :
      Tendsto (fun v => (rows F t (down p v) y).1) (nearMean B.b) (𝓝 (rows F t (flat B.b) y).1) :=
    ((evaluate ip.rp.fc.fb.hL ht).continuous.tendsto _).comp
      (Sensitivity.apply_limit hc (tendsto_const_nhds (x:=low F y)))
  have hm : Tendsto (fun v => determinant (rows F t (down p v))) (nearMean B.b)
      (𝓝 (determinant (rows F t (flat B.b)))) :=
    ((hu (1,0)).mul_const _).sub ((hu (0,1)).mul_const _)
  exact hm.eventually (eventually_ne_nhds hd)

def observe (v : X) (t : ℝ) (y : Plane) := site p m (down p (adjust F v y)) t

lemma observe_open (hv : RegularInput h v) (ht : t ∈ domK p)
    (hd : determinant (rows F t (down p v)) ≠ 0) :
    Filter.map (observe F v t) (𝓝 0) = 𝓝 (site p m (down p v) t) := by
  let e := evaluate ip.rp.fc.fb.hL ht
  let U := (m.graph 0).lower
  let d := fderiv ℝ U (down p v)
  let V := fun y => down p v + low F y
  have hu : HasStrictFDerivAt U d (V 0) := by
    rw [show V 0 = down p v by simp [V]]
    exact hv.root.hasStrictFDerivAt ((hv.root.differentiableAt (by norm_num)).hasFDerivAt) (by norm_num)
  have hV : HasStrictFDerivAt V (low F) 0 := (low F).hasStrictFDerivAt.const_add _
  have h₁ := e.hasStrictFDerivAt.comp 0 (hu.comp 0 hV)
  have h₂ := e.hasStrictFDerivAt.comp 0 hV
  have h₃ : HasStrictFDerivAt (observe F v t)
      ((e.comp (d.comp (low F))).prod (e.comp (low F))) 0 := by
    have he : observe F v t = fun y => (e (U (V y)),e (V y)) := by
      funext y
      rw [observe,adjust_down F h.hh]; rfl
    rw [he]
    exact h₁.prodMk h₂
  have he := h₃.map_nhds_eq_of_surj (full_rank _ hd)
  rwa [show observe F v t 0 = site p m (down p v) t by rw [observe,adjust_zero]] at he

end FoldExit.Profiles
