module

public import Solution.Damped.SlowPacket

@[expose] public section

/-! # Uniform constants on short slow intervals for the positive indices -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Damped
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

structure Constants (h : Setup ip B m E b θ I) (x : Input) where
  K : ℝ
  C : ℝ
  L : ℝ
  cut : ℕ
  smooth : Gain K
  fast : HessianControl p.f h.R C
  slow : HessianControl p.g h.R C
  lip : 0 < L
  control : ∀ {ε T : ℝ} {y : Input}, Motion h x y ε T → ∀ t ∈ Icc 0 T,
    Coupling.Controlled p 3 (dissipation p B.b) L (Coupling.actual p ε (m.run 0 ε x) t)
  large : Cut p L cut

lemma constants_exist (P : Base h x j α false) : Nonempty (Constants h x) := by
  obtain ⟨K,hk⟩ := gain_exists
  obtain ⟨C,hf,hg⟩ := common_bound h
  obtain ⟨L,hl,hc⟩ := actual_control P 3
  obtain ⟨i,hi⟩ := Deep.cut_exists ip.rp.fc.fb.hL L
  exact ⟨K,C,L,i,hk,hf,hg,hl,hc,hi⟩

def Constants.factor (A : Constants h x) := Deep.gain p A.cut 3 (dissipation p B.b)

def Constants.short (A : Constants h x) (τ : ℝ) :=
  τ * feedback A.factor A.L ≤ 1/2

lemma Constants.factor_pos (A : Constants h x) : 0 < A.factor :=
  gain_positive p _ _ h.W.slope

structure Pulse (A : Constants h x) (y : Input) (ε T : ℝ) (d n j : ℕ) (α : ℝ) : Prop where
  wave : Perturbation h x y ε T false p.h n j α
  short : A.short (ε*T)
  index : 0 < d
  small : ε * μ p n ≤ 1
  size : (rough h A.K + 2) * waveAmp p n α ≤ 1
  lower : ∀ t ∈ Icc 0 T, LowerOn p p.f d (m.run 0 ε x) (m.run 0 ε y) t ∧
    LowerOn p p.g d (m.run 0 ε x) (m.run 0 ε y) t

variable {A₀ : Constants h x}

lemma mu_zero (p : Model) (he : Tendsto e atTop (𝓝[>] 0))
    (hg : regime p false d N e) {k : ℕ} (hk : k ≤ d) :
    Tendsto (fun i => e i * μ p (N i)^k) atTop (𝓝 0) := by
  have hp : ∀ᶠ i in atTop, 0 < e i := he.eventually self_mem_nhdsWithin
  have hm (i : ℕ) : μ p (N i) ≤ q p (N i) := le_add_of_nonneg_left zero_le_one
  change Tendsto (fun i => e i * q p (N i)^d) atTop (𝓝 0) at hg
  refine squeeze_zero' ?_ ?_ hg
  · exact hp.mono fun i hi => mul_nonneg hi.le (pow_nonneg (mu_nonneg _ _) _)
  exact hp.mono fun i hi => mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (mu_nonneg _ _) (hm i) k).trans
      (pow_le_pow_right₀ (q_ge_one _ _) hk)) hi.le

lemma pulses (J : Upper.Context h) (H : Segments h) (P : Base h x j α false)
    (hi : I.idx = some d) (hd : 0 < d) (hn : Tendsto N atTop atTop) (he : Tendsto e atTop (𝓝[>] 0))
    (hg : regime p false d N e) (ht : τ ∈ Ioc 0 θ) (hs : A₀.short τ) :
    ∀ᶠ i in atTop, Pulse A₀ ((waves p false x j α ∘ N) i) (e i) (τ/e i) d (N i) j α := by
  have hp := P.live hn he ht
  have hc := lower_on J H hi (hp.mono fun _ hi' => hi'.toMotion) he
  have hz := mu_zero p he hg (k:=1) hd
  simp only [pow_one] at hz
  have ha := (height_zero ip.rp.fc.fb.hL h.hh hn α).const_mul (rough h A₀.K + 2)
  rw [mul_zero] at ha
  filter_upwards [hp,hc,hz.eventually (gt_mem_nhds one_pos),
    ha.eventually (gt_mem_nhds one_pos)] with i hi' hc' hz' ha'
  refine ⟨hi',?_,hd,hz'.le,ha'.le,hc'⟩
  rwa [mul_div_cancel₀ _ hi'.param.1.ne']

end FoldExit.Damped
