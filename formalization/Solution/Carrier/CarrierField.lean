module

public import Solution.Carrier.SmoothCarrier

@[expose] public section

/-! # The slow-variable derivative along the base path and at its stationary limit -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Carrier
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

def multiplier (p : Model) (m : Family) (x : Input) (n : ℕ) (ε T : ℝ) :=
  Principal.along p (dy p.f) ε (m.run 0 ε x) T (ε*μ p n)

def settled (p : Model) (m : Family) (x : Input) :=
  limitField p (dy p.f) m x (some 0) 1

lemma multiplier_at (p : Model) (m : Family) (x : Input) (hn : 0 < μ p n) (he : 0 < ε)
    (ht : t ∈ Icc 0 T) :
    multiplier p m x n ε T (ε*μ p n*t) = (Coupling.actual p ε (m.run 0 ε x) t).fv := by
  rw [multiplier,Principal.along,Coupling.atTime,mul_div_cancel_left₀ _ (mul_pos he hn).ne',
    clip_eq ht]
  rfl

lemma multiplier_cont (P : Motion h x y ε T) (n : ℕ) :
    Continuous (multiplier p m x n ε T) :=
  along_cont P (h.W.region.fast.partial (0,1,0)) _

lemma multiplier_sob (P : Motion h x y ε T) (A : Damped.Constants h x) (n : ℕ) (s : ℝ) :
    Sob p 3 (multiplier p m x n ε T s) A.L := by
  obtain ⟨a,ha,hc⟩ := (A.control P _ (clip_mem P.time (s/(ε*μ p n)))).fv
  exact ha.mono ((le_mul_of_one_le_left ha.nn (cost_one p _)).trans hc)

lemma multiplier_limit (J : Upper.Context h) (P : Base h x j α false)
    (hn : Tendsto N atTop atTop) (he : Tendsto e atTop (𝓝[>] 0))
    (hg : regime p false d N e) (hd : 0 < d) (hτ : 0 < τ) (hs : 0 < s) :
    Tendsto (fun i => multiplier p m x (N i) (e i) (τ/e i) s) atTop (𝓝 (settled p m x)) := by
  have hm := Damped.mu_zero p he hg (k:=1) hd
  simp only [pow_one] at hm
  have hr : approaches (rates p false N e) (some 0) := hm
  have ht := along_limit J P.member P.regular (scales ip.rp.fc.fb.hL hn he false)
    (show FoldExit.allowed (some 0) from le_rfl) hr hτ hs (φ:=dy p.f) (h.W.region.fast.partial (0,1,0))
  simpa only [multiplier,rates,frequency,Injection.speed,Bool.false_eq_true,ite_false,
    settled,limitField,translated,ite_true] using ht

lemma settled_sob (J : Upper.Context h) (P : Base h x j α false)
    (hn : Tendsto N atTop atTop) (he : Tendsto e atTop (𝓝[>] 0))
    (hg : regime p false d N e) (hd : 0 < d) (ht : τ ∈ Ioc 0 θ) (A : Damped.Constants h x) :
    Sob p 3 (settled p m x) A.L := by
  exact (sob_closed p 3 A.L).mem_of_tendsto (multiplier_limit J P hn he hg hd ht.1 one_pos)
    ((P.live hn he ht).mono fun i hi => multiplier_sob hi.toMotion A (N i) 1)

def variation (L : ℝ) (u w : X) := Real.sqrt ((L+L)*‖u-w‖)

lemma variation_nn (L : ℝ) (u w : X) : 0 ≤ variation L u w := Real.sqrt_nonneg _

lemma variation_sob (hu : Sob p 3 u L) (hw : Sob p 3 w L) :
    Sob p 1 (u-w) (variation L u w) :=
  intermediate ((sob_sub hu hw).drop (by decide))

lemma variation_bound (hu : Sob p 3 u L) (hw : Sob p 3 w L) : variation L u w ≤ L+L := by
  have hl := hu.nn
  apply Real.sqrt_le_iff.mpr
  rw [sq]
  exact ⟨by positivity,mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add hu.norm hw.norm)) (by positivity)⟩

end FoldExit.Carrier
