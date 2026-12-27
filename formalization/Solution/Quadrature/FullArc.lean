module

public import Solution.Quadrature.DensitySmoothing

@[expose] public section

/-! # Uniform spatial bounds on the entire untruncated arc -/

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

lemma graph_source_pair (hr : Region ip R)
    (hi : Inputs ip.rp.fc.fb.gp s₀ c₁ c₂ V₁ V₂) (hs : CoeffError.floor p rank s₀ l)
    (hl : ∀ i, Range p R ip.R_inc 0 (face ip (rank i) (V₁ i) (c₁ i)) (V₁ i))
    (hu : ∀ i, Range p R ip.R_inc 0 (face ip 0 (V₂ i) (c₂ i)) (V₂ i)) :
    SmoothPair p s₀ (fun i => source p (rank i) (chart ip (rank i)) (c₁ i) (V₁ i))
      (fun i => source p 0 (chart ip 0) (c₂ i) (V₂ i)) := by
  have hp := (mean_zero_pair (reaction_pair hr hr.slow
    (fast_pair ip.rp.fc hi hs) (slow_pair hi) hl hu)).project hs
  have hf : regularFamily p (fun _ : ι => flat (-1)) :=
    fun j => ⟨|(-1:ℝ)|,by norm_num,fun _ => sob_flat p j (-1)⟩
  refine ((repeat_pair hi.close.nn hf).add hp).congr (fun _ => rfl) ?_
  intro i
  rw [source,FoldExit.G,proj_zero]
  rfl

structure FullPoint (d₀ : RangeData h) where
  z : Test d₀
  t : ℝ
  ht : t ∈ Icc 0 (width z 0)

abbrev FullPoint.height (u : FullPoint d₀) := mean u.z 0+u.t
abbrev FullPoint.slowState (u : FullPoint d₀) := (stage u.z 0).v

lemma full_inputs (J : Bounds d₀) :
    Inputs ip.rp.fc.fb.gp (fun _ : FullPoint d₀ => 1) FullPoint.height FullPoint.height
      FullPoint.slowState FullPoint.slowState := by
  have hv (u : FullPoint d₀) := (test_inputs d₀).right u.z
  have hu : regularFamily p (FullPoint.slowState (d₀:=d₀)) :=
    restrict_regular (test_inputs d₀).full FullPoint.z
  refine ⟨paired.pair ?_ (repeat_pair (s₀:=fun _ => 1) (fun _ => zero_le_one) hu).pair,hv,hv,hu⟩
  refine ⟨_,ip.rp.fc.fb.gp.hA_pos,fun u => ?_⟩
  have he : ‖u.height‖ ≤ ip.rp.fc.fb.gp.A_g := by
    rw [Real.norm_eq_abs]
    exact (domain_iff.mp (J.frames u.z 0 u.t u.ht).valid).1.le
  exact ⟨he,he,by rw [sub_self,norm_zero,mul_one]; exact ip.rp.fc.fb.gp.hA_pos.le⟩

lemma full_source (J : Bounds d₀) :
    regularFamily p (fun u : FullPoint d₀ => source p 0 (chart ip 0) u.height u.slowState) := by
  have hr (u : FullPoint d₀) := face_range h.W.region (J.frames u.z 0 u.t u.ht)
  have hs : CoeffError.floor p (fun _ : FullPoint d₀ => 0) (fun _ => 1) 0 :=
    fun _ => by simp
  exact (graph_source_pair h.W.region (full_inputs J) hs hr hr).full

lemma full_difference (J : Bounds d₀) (j : ℕ) :
    ∃ A > (0:ℝ), ∀ z : Test d₀, ∀ t ∈ Icc 0 (width z 0), Sob p j (slowAt z 0 t) A := by
  obtain ⟨A,hA,ha⟩ := full_source J j
  refine ⟨A+A,by linarith,fun z t ht => ?_⟩
  have hv := sob_sub (ha ⟨z,t,ht⟩) (ha ⟨z,0,left_mem_Icc.mpr (J.positive z 0).le⟩)
  have he := slow_zero z 0
  rw [slowAt,frozenDiff] at he ⊢
  rw [← sub_eq_zero.mp he]
  exact hv

end FoldExit.Quadrature
