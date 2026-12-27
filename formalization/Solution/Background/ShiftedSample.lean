module

public import Solution.Background.EarlyBackground

public section

/-! # Sampling the clamped field under bounded translations of fast time -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Background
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

lemma subscale (H : Scaling e l) (hφ : Tendsto φ₀ atTop atTop) :
    Scaling (e ∘ φ₀) (l ∘ φ₀) :=
  ⟨H.eps.comp hφ,hφ.eventually H.pos,H.relative.comp hφ⟩

lemma subrate (ha : approaches l lam) (hφ : Tendsto φ₀ atTop atTop) :
    approaches (l ∘ φ₀) lam := by
  cases lam with
  | none => exact (show Tendsto l atTop atTop from ha).comp hφ
  | some a => exact (show Tendsto l atTop (𝓝 a) from ha).comp hφ

lemma lag_zero (H : Scaling e l) (s : ℝ) (ht : Tendsto ts atTop (𝓝 t)) :
    Tendsto (fun i => e i*(s/l i+ts i)) atTop (𝓝 0) := by
  have ha := H.relative.const_div_atTop s
  have hb := (H.eps.mono_right nhdsWithin_le_nhds).mul ht
  have hc := ha.add hb
  rw [zero_mul,zero_add] at hc
  refine hc.congr' ?_
  filter_upwards [H.positive,H.pos] with i he hl
  rw [mul_add,div_div_eq_mul_div,mul_comm s,mul_div_assoc]

lemma shifted (J : Upper.Context h) (hx : x ∈ ball p B) (hs : regularData p x)
    (H : Scaling e l) (ha : FoldExit.allowed lam) (hr : approaches l lam)
    (hτ : 0 < τ) (hs' : 0 < s) (hn : ∀ i, 0 ≤ ts i) (ht : Tendsto ts atTop (𝓝 t)) :
    let T := fun i => clip (τ/e i) (s/l i+ts i)
    Tendsto (fun i => (m.run 0 (e i) x).u (T i)) atTop (𝓝 (translated p m x lam s t)) ∧
    Tendsto (fun i => (m.run 0 (e i) x).v (T i)) atTop (𝓝 (down p x.2)) := by
  intro T
  have hp : ∀ᶠ i in atTop, 0 < s/l i+ts i :=
    H.pos.mono fun i hi => add_pos_of_pos_of_nonneg (div_pos hs' hi) (hn i)
  have hf := (data h hx).translate ha hs' H.pos hr (Eventually.of_forall hn) ht
  have hz := lag_zero H s ht
  obtain ⟨hu,hv⟩ := early J hx hs H.eps hp hz hf
  have he : ∀ᶠ i in atTop, s/l i+ts i = T i := by
    filter_upwards [hp,H.positive,hz.eventually (gt_mem_nhds hτ)] with i h₁ h₂ h₃
    exact (clip_eq ⟨h₁.le,(le_div_iff₀' h₂).mpr (le_of_lt h₃)⟩).symm
  exact ⟨hu.congr' (he.mono fun _ hi => congrArg _ hi),
    hv.congr' (he.mono fun _ hi => congrArg _ hi)⟩

end FoldExit.Background
