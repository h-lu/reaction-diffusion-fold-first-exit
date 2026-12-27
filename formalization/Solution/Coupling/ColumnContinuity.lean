module

public import Solution.Coupling.UniformColumns

@[expose] public section

/-! # Continuity of the clamped coefficient paths -/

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
variable {P : Layer p} {layers : ℕ → Layer p} {D : Trial p ε T w}
  {tr : ∀ i, Trial p (e i) (τ/e i) w}
variable {err : ℕ → ℝ → ℝ}
open FoldExit.Probe
open FoldExit.Separation hiding mass
variable {R₁ : Linearized W (down p x.2)}

variable {φ : Reaction}

lemma react_joint (hl : 0 < p.L) (hf : regularOn φ δ) (hr : Range p δ C ε u v) :
    ContinuousAt (fun q : ℝ × X × X => react p φ q.1 q.2.1 q.2.2) (ε,u,v) := by
  unfold react
  exact (contDiffAt_pointwise (r:=φ) (e:=ε) (u:=u) (v:=v) hl
    (fun s _ => hf _ (hr.inside hl s))).continuousAt

lemma react_tendsto {ι : Type*} {l : Filter ι} {e' : ι → ℝ} {u' v' : ι → X}
    (hl : 0 < p.L) (hf : regularOn φ δ) (hr : Range p δ C ε u v)
    (he : Tendsto e' l (𝓝 ε)) (hu : Tendsto u' l (𝓝 u)) (hv : Tendsto v' l (𝓝 v)) :
    Tendsto (fun i => react p φ (e' i) (u' i) (v' i)) l (𝓝 (react p φ ε u v)) := by
  have ht := (react_joint hl hf hr).tendsto.comp (he.prodMk_nhds (hu.prodMk_nhds hv))
  simp only [Function.comp_def] at ht
  exact ht

def clip (T t : ℝ) := min (max t 0) T

lemma clip_mem (ht : 0 ≤ T) (t : ℝ) : clip T t ∈ Icc 0 T :=
  ⟨le_min (le_max_right _ _) ht,min_le_right _ _⟩

lemma clip_eq (ht : t ∈ Icc 0 T) : clip T t = t := by
  rw [clip,max_eq_left ht.1,min_eq_left ht.2]

lemma clip_cont (T : ℝ) : Continuous (clip T) := by unfold clip; fun_prop

def atTime (p : Model) (φ : Reaction) (ε : ℝ) (r : Run) (T t : ℝ) :=
  react p φ ε (r.u (clip T t)) (r.v (clip T t))

lemma actual_cont (H : Motion h x y ε T) (hf : regularOn φ h.R) :
    Continuous (atTime p φ ε (m.run 0 ε x) T) := by
  have hv := (h.H.entry 0 x H.base ε H.param).stopped.mild H.live.1
  have hu := hv.1.2.1.comp_continuous (clip_cont T) (clip_mem H.time)
  have hw := hv.2.2.1.comp_continuous (clip_cont T) (clip_mem H.time)
  exact continuous_iff_continuousAt.mpr fun t => react_tendsto ip.rp.fc.fb.hL hf
    (H.pair (clip_mem H.time t)).data.start tendsto_const_nhds
      (hu.tendsto t) (hw.tendsto t)

def leadingOp (hl : 0 < p.L) (ε : ℝ) (r : Run) (T t : ℝ) :=
  (actual p ε r (clip T t)).first hl

def watchingOp (hl : 0 < p.L) (ε : ℝ) (r : Run) (T t : ℝ) :=
  (actual p ε r (clip T t)).third hl

lemma actual_stable (H : Motion h x y ε T) (hL : 0 ≤ L)
    (hc : ∀ t ∈ Icc 0 T, Controlled p k (dissipation p B.b) L (actual p ε (m.run 0 ε x) t)) :
    Kernel.Stable (dissipation p B.b) (leadingOp ip.rp.fc.fb.hL ε (m.run 0 ε x) T) ∧
      Observer L (watchingOp ip.rp.fc.fb.hL ε (m.run 0 ε x) T) := by
  have hl := ip.rp.fc.fb.hL
  have h₁ := (mulXCLM p hl).continuous.comp (actual_cont H (h.W.region.fast.partial (1,0,0)))
  have h₂ := (mulXCLM p hl).continuous.comp (actual_cont H (h.W.region.slow.partial (1,0,0)))
  exact ⟨⟨h.W.slope,h₁,fun t => (hc _ (clip_mem H.time t)).negative hl⟩,
    ⟨hL,QCLM.continuous.comp ((h₂.comp continuous_fst).clm_apply continuous_snd),
      fun t => (hc _ (clip_mem H.time t)).observe hl⟩⟩

end FoldExit.Coupling
