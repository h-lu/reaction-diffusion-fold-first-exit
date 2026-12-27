module

public import Solution.Defect.SquareScale

public section

/-! # Products of small and bounded square integrals -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Defect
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

lemma BoundedSq.add (H : BoundedSq τ e ω₀ Y₁) (G : BoundedSq τ e ω₀ Y₂) (S : ScaleAt τ e ω₀) :
    BoundedSq τ e ω₀ (fun i t => Y₁ i t + Y₂ i t) := by
  obtain ⟨K,hK,h₁⟩ := H.limited
  obtain ⟨L,hL,h₂⟩ := G.limited
  refine ⟨(H.regular.and G.regular).mono (fun _ hi => hi.1.plus hi.2),2*(K+L),by positivity,?_⟩
  filter_upwards [S.ready,H.regular,G.regular,h₁,h₂] with i hi hu hv hx hy
  exact (rms2_sum hi.1 S.pos hi.2 hu hv).trans
    (mul_le_mul_of_nonneg_left (add_le_add hx hy) (by norm_num))

lemma BoundedSq.mul (H : BoundedSq τ e ω₀ Y₁) (hC : 0 < C) :
    BoundedSq τ e ω₀ (fun i t => C * Y₁ i t) := by
  obtain ⟨K,hK,h₁⟩ := H.limited
  refine ⟨H.regular.mono fun _ hi => hi.left hC.le,C^2*K,by positivity,?_⟩
  filter_upwards [h₁] with i hi
  rw [rms2_mul]
  exact mul_le_mul_of_nonneg_left hi (sq_nonneg _)

lemma BoundedSq.tiny (H : BoundedSq τ e ω₀ Y₁) (S : ScaleAt τ e ω₀)
    (hl : Tendsto l atTop (𝓝 0)) (hn : ∀ᶠ i in atTop, 0 ≤ l i) :
    Negligible τ e ω₀ (fun i t => l i * Y₁ i t ^ 2) := by
  obtain ⟨K,_,hK⟩ := H.limited
  have hh := hl.mul_const K
  rw [zero_mul] at hh
  refine ⟨fun i t => l i * Y₁ i t ^ 2,(H.regular.and hn).mono (fun i hi =>
    ⟨(sq_major hi.1).left hi.2,fun _ _ => le_rfl⟩),squeeze_zero' ?_ ?_ hh⟩
  · filter_upwards [S.ready,H.regular,hn] with i hi h₁ h₂
    exact mul_nonneg (inv_pos.mpr hi.2).le
      (mass_nn hi.1.le (div_pos S.pos hi.1).le ((sq_major h₁).left h₂))
  filter_upwards [hn,hK] with i hi h₁
  rw [mass_left,mul_left_comm]
  exact mul_le_mul_of_nonneg_left h₁ hi

lemma cross_young (he : 0 < ε) (ht : 0 < τ) (hc : 0 < c)
    (hR : Majorant (τ/ε) R) (hS : Majorant (τ/ε) S) (ha : 0 < a) :
    c⁻¹ * mass ε (τ/ε) (fun t => R t * S t) ≤
      a⁻¹ * rms2 ε (τ/ε) c R + a*rms2 ε (τ/ε) c S := by
  have hu := (sq_major hR).left (inv_pos.mpr ha).le
  have hv := (sq_major hS).left ha.le
  have ht' := (div_pos ht he).le
  have hh : ∀ t ∈ Icc 0 (τ/ε), R t*S t ≤ a⁻¹*R t^2 + a*S t^2 := by
    intro t h
    apply (mul_le_mul_iff_right₀ ha).mp
    rw [mul_add,mul_inv_cancel_left₀ ha.ne']
    nlinarith only [sq_nonneg (R t-a*S t),sq_nonneg (R t),sq_nonneg (a*S t)]
  have hm := mass_mono he.le ht' (hR.times hS) (hu.plus hv) hh
  rw [mass_add _ ht' hu hv,mass_left,mass_left] at hm
  exact (mul_le_mul_of_nonneg_left hm (inv_pos.mpr hc).le).trans_eq (by unfold rms2; ring)

lemma Vanishing.cross (H : Vanishing τ e ω₀ Y₁) (G : BoundedSq τ e ω₀ Y₂) (S : ScaleAt τ e ω₀) :
    Negligible τ e ω₀ (fun i t => Y₁ i t * Y₂ i t) := by
  obtain ⟨K,hK,h₁⟩ := G.limited
  refine ⟨fun i t => Y₁ i t * Y₂ i t,(H.regular.and G.regular).mono
    (fun _ hi => ⟨hi.1.times hi.2,fun _ _ => le_rfl⟩),?_⟩
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let a := δ/2/K
  have ha : 0 < a := by unfold a; positivity
  have ht := H.small.const_mul a⁻¹
  rw [mul_zero] at ht
  filter_upwards [H.regular,G.regular,S.ready,h₁,ht.eventually (gt_mem_nhds (half_pos hδ))]
    with i hR hS hi hb hs
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (inv_pos.mpr hi.2).le
    (mass_nn hi.1.le (div_pos S.pos hi.1).le (hR.times hS)))]
  refine (cross_young hi.1 S.pos hi.2 hR hS ha).trans_lt ?_
  exact (add_lt_add_of_lt_of_le hs (mul_le_mul_of_nonneg_left hb ha.le)).trans_eq
    (by unfold a; rw [div_mul_cancel₀ _ hK.ne',add_halves])

end FoldExit.Defect
