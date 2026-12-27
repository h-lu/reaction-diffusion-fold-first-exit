module

public import Solution.FirstVariation.ReducedGuide

@[expose] public section

/-! # Mild approximation of the lifted variation by a driven heat equation -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.FirstVariation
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
open FoldExit.Coupling FoldExit.Relaxation FoldExit.Recovery FoldExit.Regularize
variable {φ : Reaction} {ξ : X}
variable {L₀ : Linearized W v} {Ref : Guide L₀ τ w}

abbrev Guide.η (_R : Guide L₀ τ w) := L₀.path w

def Guide.drive (R : Guide L₀ τ w) (s : ℝ) := R.ξ s + R.f s

structure Lifted (R : Guide L₀ τ w) (D : Trial p ε (τ/ε) w) : Prop where
  tracks : Follows p ε τ R.drive D.ξ
  fast : D.f = relaxSource ε R.drive D.ξ
  path : ∀ t, D.η t = R.η (ε*t)
  slow : ∀ t, D.g t = R.g (ε*t)

theorem Guide.generate (R : Guide L₀ τ w) (e : ℕ → ℝ) :
    ∃ tr : ∀ i, Trial p (e i) (τ/e i) w, ∀ i, 0 < e i → Lifted R (tr i) := by
  refine extend_trials p w R.time e (fun _ D => Lifted R D) ?_
  intro i hi
  have hd : ContinuousOn R.drive (Icc 0 τ) := R.contξ.add R.contF
  obtain ⟨U,hU⟩ := follows_exists p hi R.time hd
  have hu := hU.path
  rw [← hU.path.1] at hu
  exact ⟨⟨U,fun t => R.η (e i*t),relaxSource (e i) R.drive U,fun t => R.g (e i*t),
    hu,fun _ => slow_scale hi R.slow,scale_cont hi R.slow.2.1,hU.source,
    scale_cont hi R.contG⟩,hU,rfl,fun _ => rfl,fun _ => rfl⟩

lemma Lifted.bounded (H : ∀ᶠ i in atTop, Lifted Ref (tr i)) :
    ∃ C, ∀ᶠ i in atTop, Bounded (tr i) C := by
  obtain ⟨A,_,hA⟩ := follows_bound (H.mono fun _ h => h.tracks)
  have hc : ContinuousOn Ref.drive (Icc 0 τ) := Ref.contξ.add Ref.contF
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn Ref.slow.2.1
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn Ref.contG
  refine ⟨max (max A B) (max (A+C) L),?_⟩
  filter_upwards [H,hA] with i hi ha t ht
  have he := scaled_mem hi.tracks.pos ht
  have hf : ‖(tr i).f t‖ ≤ A+C := by
    rw [hi.fast,relaxSource,neg_one_smul]
    apply (norm_add_le _ _).trans
    rw [norm_neg]
    exact add_le_add (ha t ht) (hC _ he)
  rw [hi.path,hi.slow]
  exact ⟨(ha t ht).trans ((le_max_left _ _).trans (le_max_left _ _)),
    (hB _ he).trans ((le_max_right _ _).trans (le_max_left _ _)),
    hf.trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hL _ he).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

lemma Lifted.eta (H : ∀ᶠ i in atTop, Lifted Ref (tr i)) (s : ℝ) :
    Tendsto (fun i => (tr i).η (s/e i)) atTop (𝓝 (Ref.η s)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [H] with i hi
  rw [hi.path,mul_div_cancel₀ _ hi.tracks.pos.ne']

lemma Lifted.limit (H : ∀ᶠ i in atTop, Lifted Ref (tr i))
    (he : Tendsto e atTop (𝓝[>] 0)) (hs : s ∈ Ioc 0 τ) :
    Tendsto (fun i => (tr i).ξ (s/e i)) atTop (𝓝 (Ref.ξ s)) ∧
    Tendsto (fun i => (tr i).η (s/e i)) atTop (𝓝 (Ref.η s)) ∧
    Tendsto (fun i => (tr i).f (s/e i)) atTop (𝓝 (Ref.f s)) ∧
    Tendsto (fun i => (tr i).g (s/e i)) atTop (𝓝 (Ref.g s)) := by
  have hx := follows_limit (H.mono fun _ hi => hi.tracks) he hs
    (Ref.fast s (Ioc_subset_Icc_self hs)) rfl
  refine ⟨hx,Lifted.eta H s,?_,?_⟩
  · have ht := (hx.const_smul (-1:ℝ)).add (tendsto_const_nhds (x:=Ref.drive s))
    rw [Guide.drive,neg_one_smul,neg_add_cancel_left] at ht
    refine ht.congr' ?_
    filter_upwards [H] with i hi
    rw [hi.fast,relaxSource,mul_div_cancel₀ _ hi.tracks.pos.ne',Guide.drive]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [H] with i hi
  rw [hi.slow,mul_div_cancel₀ _ hi.tracks.pos.ne']

end FoldExit.FirstVariation
