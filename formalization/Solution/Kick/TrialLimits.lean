module

public import Solution.Kick.TrialBudget

public section

/-! # Convergence in the weak norm at each positive slow time -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Kick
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
variable {ys : ℕ → Input} {tr : ∀ i : ℕ, Trial p (e i) (τ/e i) w}

lemma Slice.bounds (S : Slice J x H τ) (D : Trial p ε (τ/ε) w)
    (P : Perturbation h x y ε (τ/ε) false H n 1 α) (ha : 0 < α)
    (hσ : σ = Separation.mass p H n α) :
    sizeSum p (H+5) ε (τ/ε) (D.errU m x y σ) (D.errV m x y σ) ∈ Icc 0 (S.cost y n α D) ∧
    ∀ t ∈ Icc 0 (τ/ε), ‖lower p (H+5) (D.errV m x y σ t)‖ ≤
      D.total ip m x y τ n α σ t + S.L * S.cost y n α D := by
  subst σ
  have hl := D.linked S.model J S.short P le_rfl ha S.matrix rfl
  have ht : ε * (τ/ε) * feedback (Deep.gain p S.N₀ (H+5) (dissipation p B.b)) S.L ≤ 1/2 := by
    rw [mul_div_cancel₀ _ P.param.1.ne']
    exact S.absorb
  exact ⟨⟨hl.nonneg,hl.integral S.cut ht⟩,fun _ => hl.pointwise S.cut ht⟩

lemma Slice.integral (S : Slice J x H τ) (P : Batch h x H α τ ys N e w) (D : Accurate m x tr) :
    Tendsto (fun i => sizeSum p (H+5) (e i) (τ/e i)
      ((tr i).errU m x (ys i) (Separation.mass p H (N i) α))
      ((tr i).errV m x (ys i) (Separation.mass p H (N i) α))) atTop (𝓝 0) :=
  squeeze_zero' (P.live.mono fun i hi => (S.bounds (tr i) hi P.amp rfl).1.1)
    (P.live.mono fun i hi => (S.bounds (tr i) hi P.amp rfl).1.2) (S.vanish P D)

lemma Slice.point (S : Slice J x H τ) (P : Batch h x H α τ ys N e w) (D : Accurate m x tr)
    (hs : s ∈ Ioc 0 τ) :
    Tendsto (fun i => lower p (H+5) ((tr i).errV m x (ys i)
      (Separation.mass p H (N i) α) (s/e i))) atTop (𝓝 0) := by
  have hl := (P.total_at D hs.1).add ((S.vanish P D).const_mul S.L)
  rw [mul_zero,add_zero] at hl
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hl
  filter_upwards [P.live] with i hi
  exact (S.bounds (tr i) hi P.amp rfl).2 _
    ⟨div_nonneg hs.1.le hi.param.1.le,div_le_div_of_nonneg_right hs.2 hi.param.1.le⟩

lemma Slice.uniform_slow (S : Slice J x H τ) (P : Batch h x H α τ ys N e w)
    (D : Accurate m x tr) :
    ∀ᶠ i in atTop, ∀ t ∈ Icc 0 (τ/e i), ‖lower p (H+5) ((tr i).errV m x (ys i)
      (Separation.mass p H (N i) α) t)‖ ≤ major ip + 1 := by
  have hl := ((start_limit ip P.freq P.amp P.pulse).add (P.forcing D)).add
    ((S.vanish P D).const_mul S.L)
  rw [mul_zero,add_zero,add_zero] at hl
  filter_upwards [P.live,hl.eventually (gt_mem_nhds one_pos)] with i hi he t ht
  refine ((S.bounds (tr i) hi P.amp rfl).2 t ht).trans ?_
  unfold Trial.total transitory
  rw [add_assoc,add_assoc]
  exact add_le_add (envelope_le _ _ hi.param.1.le (major_pos ip).le ht.1)
    (by rw [← add_assoc]; exact he.le)

end FoldExit.Kick
