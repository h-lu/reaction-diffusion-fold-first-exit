module

public import Solution.Background.FrozenBackground

@[expose] public section

/-! # Translation by the fast sample time, including the two endpoint rates -/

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

def translated (p : Model) (m : Family) (x : Input) (lam : Option ℝ) (s t : ℝ) :=
  match lam with
  | none => path p m x (max t 0)
  | some a => if a = 0 then rest p m x else path p m x (s/a + max t 0)

lemma BackgroundData.range (H : BackgroundData ip B m x) (hR : Smoothing.Region ip δ)
    (ha : FoldExit.allowed lam) (hs : 0 ≤ s) (t : ℝ) :
    Range p δ ip.R_inc 0 (translated p m x lam s t) (down p x.2) := by
  refine ⟨hR.cover,by rw [abs_zero]; exact hR.pos.le,?_,H.size.le⟩
  cases lam with
  | none => exact (H.bound _ (le_max_right t _)).le
  | some a =>
    rw [translated]
    split
    · exact H.stationary
    exact (H.bound _ (add_nonneg (div_nonneg hs ha) (le_max_right _ _))).le

lemma BackgroundData.translated_cont (H : BackgroundData ip B m x)
    (ha : FoldExit.allowed lam) (hs : 0 ≤ s) :
    Continuous (translated p m x lam s) := by
  rw [show translated p m x lam s = fun t => translated p m x lam s t from rfl]
  cases lam with
  | none => exact H.cont.comp_continuous (continuous_id.max continuous_const) (fun t => le_max_right t 0)
  | some a =>
    by_cases hz : a = 0
    · simp only [translated,hz,↓reduceIte]; exact continuous_const
    simp only [translated,hz,↓reduceIte]
    exact H.cont.comp_continuous (continuous_const.add (continuous_id.max continuous_const))
      fun t => add_nonneg (div_nonneg hs ha) (le_max_right t 0)

lemma BackgroundData.translate (H : BackgroundData ip B m x) (ha : FoldExit.allowed lam)
    (hs : 0 < s) (hp : ∀ᶠ i in atTop, 0 < l i) (hl : approaches l lam)
    (hn : ∀ᶠ i in atTop, 0 ≤ ts i) (ht : Tendsto ts atTop (𝓝 t)) :
    Tendsto (fun i => path p m x (s/l i + ts i)) atTop (𝓝 (translated p m x lam s t)) := by
  have ht' := ge_of_tendsto ht hn
  have hi := (hp.and hn).mono fun i hi =>
    add_nonneg (div_nonneg hs.le hi.1.le) hi.2
  have finite {a : ℝ} (ha : 0 ≤ a) (hl : Tendsto (fun i => s/l i) atTop (𝓝 a)) :
      Tendsto (fun i => path p m x (s/l i + ts i)) atTop (𝓝 (path p m x (a+t))) :=
    (H.cont _ (add_nonneg ha ht')).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hl.add ht,hi⟩)
  cases lam with
  | none =>
    change Tendsto l atTop atTop at hl
    rw [translated,max_eq_left ht']
    simpa only [zero_add] using finite le_rfl (hl.const_div_atTop s)
  | some a =>
    change Tendsto l atTop (𝓝 a) at hl
    rw [translated,max_eq_left ht']
    split
    · subst a
      have h₁ : Tendsto l atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hl,hp⟩
      have h₂ : Tendsto (fun i => s/l i) atTop atTop := by
        simpa only [div_eq_mul_inv,Function.comp_def] using (tendsto_const_mul_atTop_of_pos hs).mpr
          ((tendsto_inv_nhdsGT_zero (𝕜:=ℝ)).comp h₁)
      exact H.limit.comp (tendsto_atTop_mono' _ (hn.mono fun _ hi => le_add_of_nonneg_right hi) h₂)
    next hz => exact finite (div_nonneg hs.le ha) (tendsto_const_nhds.div hl hz)

end FoldExit.Background
