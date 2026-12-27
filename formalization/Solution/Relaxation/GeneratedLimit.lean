module

public import Solution.Relaxation.ReferencePair

public section

/-! # Consistency of the generated fast and slow variations -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Relaxation
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Packets
open FoldExit.Separation hiding mass
open FoldExit.Convolution FoldExit.LocalFlow FoldExit.Dual FoldExit.Leakage
open FoldExit.Tails MeasureTheory
variable {γ L A M T D : ℝ} {r₁ r₂ : Run} {u₀ v₀ : X} {U V f g₁ : ℝ → X}
  {P R Y Z : ℝ → ℝ} {J : Upper.Context h}
open FoldExit.Homogeneous
open FoldExit.Injection
variable {u' v' z z' ξ η : X} {u₁ v₁ : ℝ → X} {N₀ : ℕ} {τ : ℝ}
variable {D₀ : ℝ} {F₁ G₁ F₂ G₂ : ℝ → ℝ} {a₁ b₁ : ℝ → X} {y₀ : X}
open FoldExit.Impulse
open FoldExit.Deep FoldExit.SmoothInput
variable {σ : ℝ} {X₁ X₂ : ℝ → X}
variable {ys : ℕ → Input} {tr : ∀ i : ℕ, Kick.Trial p (e i) (τ/e i) w}
open FoldExit.Kick FoldExit.Recovery
variable {R₀ : ℝ} {ψ : Reaction}
open FoldExit.Regularize
variable {z₁ z₂ : ℝ → X}
variable {seqU : ℕ → ℝ → X}
open FoldExit.Sensitivity
variable {W : Sensitivity.Domain ip B m}
variable {Ref : Reference p τ w}

lemma Generated.bounded (H : ∀ᶠ i in atTop, Generated Ref (tr i)) :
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

lemma Generated.eta (H : ∀ᶠ i in atTop, Generated Ref (tr i)) (s : ℝ) :
    Tendsto (fun i => (tr i).η (s/e i)) atTop (𝓝 (Ref.η s)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [H] with i hi
  rw [hi.path,mul_div_cancel₀ _ hi.tracks.pos.ne']

lemma Generated.matches (H : ∀ᶠ i in atTop, Generated Ref (tr i))
    (he : Tendsto e atTop (𝓝[>] (0:ℝ))) (hs : s ∈ Ioc 0 τ)
    (hu : Tendsto (fun i => (m.run 0 (e i) x).u (s/e i)) atTop (𝓝 (Ref.u s)))
    (hv : Tendsto (fun i => (m.run 0 (e i) x).v (s/e i)) atTop (𝓝 (Ref.v s))) :
    Matches m x tr s := by
  have hh := Ioc_subset_Icc_self hs
  have hx := follows_limit (H.mono fun _ hi => hi.tracks) he hs (Ref.fast s hh) rfl
  refine ⟨_,_,_,_,hu,hv,hx,Generated.eta H s,?_,?_⟩
  · have ht := (hx.const_smul (-1:ℝ)).add (tendsto_const_nhds (x:=Ref.drive s))
    rw [Reference.drive,neg_one_smul,neg_add_cancel_left,(Ref.fields s hh).1] at ht
    refine ht.congr' ?_
    filter_upwards [H] with i hi
    rw [hi.fast,relaxSource,mul_div_cancel₀ _ hi.tracks.pos.ne',Reference.drive,(Ref.fields s hh).1]
  rw [← (Ref.fields s hh).2]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [H] with i hi
  rw [hi.slow,mul_div_cancel₀ _ hi.tracks.pos.ne']

end FoldExit.Relaxation
