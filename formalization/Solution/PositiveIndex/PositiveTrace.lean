module

public import Solution.PositiveIndex.PositiveSource

public section

/-! # Matching the short interval for the amplified source and the linearized response -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.PositiveIndex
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
variable {z₀ : ℝ × ℝ} {u' v' ξ η : X}
variable {w' : X} {c₀ : ℝ}
open FoldExit.Expansion
variable {D₀ : ℝ}
variable {A₀ : Damped.Constants h x}
open FoldExit.Damped FoldExit.Homogeneous
open FoldExit.Packets hiding packet
variable {hγ : 0 < γ} {z₁ : ℕ → X}
open FoldExit.Carrier
variable {H₀ : Coupling.Columns} {ξ₀ η₀ ρ₀ : X} {a₀ c₁ D₁ D₂ : ℝ}
variable {Y₁ Y₂ : ℕ → ℝ → ℝ} {ω₀ : ℕ → ℝ}
open FoldExit.Defect
variable {r' : Run}

lemma common_trace (J : Upper.Context h) (P : Base h x j α false)
    (hn : Tendsto N atTop atTop) (he : Tendsto e atTop (𝓝[>] 0))
    (hw : B.δ < W.radius) (R₁ : Linearized W (down p x.2))
    (H : Scaling e l) (ha : FoldExit.allowed lam) (hr : approaches l lam)
    (hg : ∀ s, g s = QCLM (g s)) (A : Damped.Constants h x)
    (hF : ∀ τ ∈ Ioc 0 θ, A.short τ → ∃ F G : ℕ → ℝ → X, Profiles F G f g ∧
      accurate ip m x (waves p false x j α ∘ N) τ (depth p d) e (unitSeq p false d α N e) l F G) :
    Trace h x (waves p false x j α ∘ N) e (unitSeq p false d α N e) R₁
      (Background.direction ip.rp.fc.fb.hL m x lam f g) := by
  obtain ⟨L,hL,hc⟩ := actual_control P (depth p d)
  obtain ⟨n,hn'⟩ := Deep.cut_exists ip.rp.fc.fb.hL L
  obtain ⟨δ,hδ,hsmall⟩ := Deep.small_time A.factor_pos A.lip h.time.1
  obtain ⟨τ,ht,hs⟩ := Deep.small_time (Deep.gain_positive p n (depth p d) h.W.slope)
    hL hδ.1
  have ht' : τ ∈ Ioc 0 θ := ⟨ht.1,ht.2.trans hδ.2⟩
  have hs' : A.short τ := (mul_le_mul_of_nonneg_right ht.2
    (Deep.feedback_pos A.factor_pos A.lip).le).trans hsmall
  obtain ⟨F,G,hp,hb⟩ := hF τ ht' hs'
  have hP := (P.live hn he ht').mono fun _ hi => hi.toMotion
  obtain ⟨γ,K,hk⟩ := measured J P hP H ha hr ht'.1 hp
  obtain ⟨tr,htr⟩ := fitted_exists hP he ht' (ball_member h.hh hw P.member) R₁ hL.le
    hc (Background.direction ip.rp.fc.fb.hL m x lam f g)
  exact measured_trace P hn he rfl rfl ht' ⟨n,hn',hs⟩ hL.le hc hk hb
    (fixed_direction _ _ _ _ _ hg) rfl htr

theorem higher_trace (J : Upper.Context h) (H : Segments h) (P : Base h x j α false)
    (hw : B.δ < W.radius) (R₁ : Linearized W (down p x.2))
    (hi : I.idx = some d) (hd : 0 < d) :
    Responds P R₁ d (fun lam => effective ip.rp.fc.fb.hL m false d lam j x) := by
  intro N e lam hn he hg _ ha hr
  obtain ⟨A⟩ := constants_exist P
  have hl := ip.rp.fc.fb.hL
  have h₁ := scales hl hn he false
  have h₂ := ratio_allowed ha false d
  have h₃ := ratios hl hn he hg hr
  refine common_trace J P hn he hw R₁ h₁ h₂ h₃ (target_Q _ _ _ _ _ _) A ?_
  intro τ ht hs
  have hm := (P.live hn he ht).mono fun _ hi => hi.toMotion
  have hf := weight_regular h.W.region h.W.region.fast false d
  have hg' := weight_regular h.W.region h.W.region.slow false d
  exact ⟨_,_,source_profiles J P.member P.regular hm h₁ h₂ h₃ ht.1 hf hg'
    (shape hl j) (Sampling.mix hl j),higher_source (series J H P hi hd hn he hg ht hs)⟩

theorem full_trace (J : Upper.Context h) (H : Segments h) (P : Base h x j α fast)
    (hw : B.δ < W.radius) (R₁ : Linearized W (down p x.2)) (hi : I.idx = some d) :
    Responds P R₁ d (fun lam => effective ip.rp.fc.fb.hL m fast d lam j x) := by
  by_cases hd : fast = true ∨ d = 0
  · exact single_trace J P hw R₁ hd
  push Not at hd
  obtain ⟨hf,h₀⟩ := hd
  cases fast
  · exact higher_trace J H P hw R₁ hi (Nat.pos_of_ne_zero h₀)
  simp at hf

end FoldExit.PositiveIndex
