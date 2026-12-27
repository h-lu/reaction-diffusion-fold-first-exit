module

public import Solution.Stationary.EquilibriumData

@[expose] public section

/-! # Passage of the uniform column estimate through the frozen limit -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Stationary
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
open FoldExit.Detection FoldExit.Curvature
variable {a₀ b₀ : ℝ} {s₁ : ℕ → ℝ} {w₁ : ℕ → X} {D₁ : Box} {ι : Type} {l₀ : Filter ι}

def dissipative (hl : 0 < p.L) (γ : ℝ) (u v : X) :=
  ∀ w, ‖mulXCLM p hl (react p (dx p.f) 0 u v) w - (-γ) • w‖ ≤ γ/2 * ‖w‖

lemma frozen_negative (h : Setup ip B m E b θ I) (hx : x ∈ ball p B)
    (hy : tiny p B.b b x) (ht : 0 ≤ t) :
    dissipative ip.rp.fc.fb.hL (dissipation p B.b) (Background.path p m x t) (down p x.2) := by
  obtain ⟨Z,hz,_,_,hu⟩ := h.H.frozen_memory 0 hx
  have H := data h hx
  have hr : Range p h.R ip.R_inc 0 (Background.path p m x t) (down p x.2) :=
    ⟨h.W.region.cover,by rw [abs_zero]; exact h.W.region.pos.le,(H.bound t ht).le,H.size.le⟩
  have hu' := (hu t ht).tendsto_at (right_mem_Icc.mpr ht)
  rw [← frozen_unique ip.rp.fc.fb.hL H.solution hz t ht] at hu'
  have hv := ((h.H.freeze 0 hx).slow t ht).tendsto_at (right_mem_Icc.mpr ht)
  simp only [proj_zero] at hv
  have hl := ip.rp.fc.fb.hL
  have hc := react_tendsto hl (h.W.region.fast.partial (1,0,0)) hr zero_time hu' hv
  intro w
  have h₁ := (((mulXCLM p hl).flip w).continuous.tendsto _).comp hc
  have h₂ := (h₁.sub_const ((-dissipation p B.b) • w)).norm
  have hh := zero_time.mul_const t
  rw [zero_mul] at hh
  refine le_of_tendsto h₂ ?_
  filter_upwards [Ioo_mem_nhdsGT h.H.hE,Ioo_mem_nhdsGT h.W.pos,Ioo_mem_nhdsGT one_pos,
    hh.eventually_lt_const h.time.1] with ε he hs hε hd
  have hp : Motion h x x ε t := ⟨hx,hx,hy,hy,he,hs.2,hε.2.le,ht,hd.le⟩
  have hb := actual_small hp (right_mem_Icc.mpr ht)
  have h₃ := product_estimate hl hb w
  rw [lower_zero,lower_zero,mulXCLM_apply,← subtract_flat hl] at h₃
  exact h₃

lemma rest_negative (h : Setup ip B m E b θ I) (hx : x ∈ ball p B)
    (hy : tiny p B.b b x) :
    dissipative ip.rp.fc.fb.hL (dissipation p B.b) (rest p m x) (down p x.2) := by
  have H := data h hx
  have hr : Range p h.R ip.R_inc 0 (rest p m x) (down p x.2) :=
    ⟨h.W.region.cover,by rw [abs_zero]; exact h.W.region.pos.le,H.stationary,H.size.le⟩
  have hl := ip.rp.fc.fb.hL
  have hc := react_tendsto hl (h.W.region.fast.partial (1,0,0)) hr
    tendsto_const_nhds H.limit tendsto_const_nhds
  intro w
  have h₁ := (((mulXCLM p hl).flip w).continuous.tendsto _).comp hc
  exact le_of_tendsto (h₁.sub_const ((-dissipation p B.b) • w)).norm
    ((eventually_ge_atTop 0).mono fun _ ht => frozen_negative h hx hy ht w)

lemma stable (h : Setup ip B m E b θ I) (hx : x ∈ ball p B)
    (hy : tiny p B.b b x) (ha : FoldExit.allowed lam) (hs : 0 < s) :
    Kernel.Stable (dissipation p B.b) (potential ip.rp.fc.fb.hL m x lam s) := by
  refine ⟨h.W.slope,(paths_cont h hx ha hs).1,?_⟩
  intro t
  change dissipative _ _ (translated p m x lam s t) _
  cases lam with
  | none => exact frozen_negative h hx hy (le_max_right _ _)
  | some a =>
    rw [translated]
    split
    · exact rest_negative h hx hy
    exact frozen_negative h hx hy (add_nonneg (div_nonneg hs.le ha) (le_max_right _ _))

end FoldExit.Stationary
