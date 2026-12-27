module

public import Solution.Background.ShiftedColumns

public section

/-! # Uniform convergence on fast time intervals and tests against convergent vectors -/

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

lemma column_tests (J : Upper.Context h) (hx : x ∈ ball p B) (hs : regularData p x)
    (H : Scaling e l) (ha : FoldExit.allowed lam) (hr : approaches l lam)
    (hτ : 0 < τ) (hs' : 0 < s) :
    LocalLimit (fun i t => atLead ip.rp.fc.fb.hL m x τ e i (s/l i+t))
      (potential ip.rp.fc.fb.hL m x lam s) ∧
    Tests (fun i t => atWatch ip.rp.fc.fb.hL m x τ e i (s/l i+t))
      (observer ip.rp.fc.fb.hL m x lam s) := by
  refine ⟨local_of_sequences (paths_cont h hx ha hs').1 ?_,?_⟩
  · intro φ ts t hφ hn ht
    exact (columns_at_shift J hx hs (subscale H hφ) ha (subrate hr hφ) hτ hs' hn ht).1
  intro t ht v ξ hξ
  exact Memory.apply_limit
    (columns_at_shift J hx hs H ha hr hτ hs' (fun _ => ht.le) tendsto_const_nhds).2 hξ

lemma shift_bound (J : Upper.Context h) (hx : x ∈ ball p B) (hs : regularData p x)
    (H : Scaling e l) (ha : FoldExit.allowed lam) (hr : approaches l lam)
    (hτ : 0 < τ) (hs' : 0 < s) (hg : 0 < γ) (hk : 0 ≤ K)
    (h₁ : ∀ᶠ i in atTop, Kernel.Stable γ (atLead ip.rp.fc.fb.hL m x τ e i))
    (h₂ : ∀ᶠ i in atTop, Observer K (atWatch ip.rp.fc.fb.hL m x τ e i)) :
    Kernel.Stable γ (potential ip.rp.fc.fb.hL m x lam s) ∧
    Observer K (observer ip.rp.fc.fb.hL m x lam s) := by
  obtain ⟨hc,hd⟩ := paths_cont h hx ha hs'
  have ht (t : ℝ) := columns_at_shift J hx hs H ha hr hτ hs'
    (fun _ => le_max_right t 0) tendsto_const_nhds
  have he (t : ℝ) : translated p m x lam s (max t 0) = translated p m x lam s t := by
    cases lam <;> simp [translated]
  refine ⟨⟨hg,hc,?_⟩,⟨hk,(hd.comp continuous_fst).clm_apply continuous_snd,?_⟩⟩
  · intro t u
    have hh := ((Memory.apply_limit (ht t).1 (tendsto_const_nhds (x:=u))).sub
      (tendsto_const_nhds (x:=(-γ) • u))).norm
    rw [potential,he] at hh
    exact le_of_tendsto hh (h₁.mono fun _ hi => hi.negative _ _)
  intro t u
  have hh := (Memory.apply_limit (ht t).2 (tendsto_const_nhds (x:=u))).norm
  rw [observer,he] at hh
  exact le_of_tendsto hh (h₂.mono fun _ hi => hi.bound _ _)

end FoldExit.Background
