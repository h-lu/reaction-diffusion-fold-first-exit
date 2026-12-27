module

public import Solution.Density.InitialGain

@[expose] public section

/-! # Uniform control up to the terminal observation after a positive time -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.Density

set_option autoImplicit false
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry FoldExit.Incoming
open FoldExit.Observation FoldExit.Estimate FoldExit.Regularity FoldExit.Smoothing
open FoldExit.ReducedError FoldExit.Tails FoldExit.LocalFlow FoldExit.Leakage FoldExit.Sensitivity FoldExit.Kernel
open FoldExit.Coupling FoldExit.Background FoldExit.Principal FoldExit.Detection

variable {p : Model} {B D : Box} {m : Family} {x y : Input} {k n j d i : ℕ}
  {a t s c C K E b θ ε L A M T γ σ δ τ α : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {W : Sensitivity.Domain ip B m} {hl : 0 < p.L}
  {u v w z : X} {ys : ℕ → Input} {ts ss : ℕ → ℝ}
  {φ ψ : Reaction} {lam : Option ℝ} {fast : Bool} {Z Y : X →L[ℝ] X}


open FoldExit.Dual FoldExit.Stationary
variable {G : ℝ → X →L[ℝ] X} {U V f g : ℝ → X}
  {P : Evolution p T K G} {H : Correction.Patch h}


lemma restart_bound (P : Evolution p T K G) (w : X) (hs : s ∈ Ico 0 T) :
    ‖P.final w‖ ≤ growth K * ‖P.path w s‖ := by
  refine le_of_tendsto (P.limit w).norm ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hs.2)] with r hr
  have ht : T-r ∈ Ico 0 T :=
    ⟨hs.1.trans (by linarith only [hr.2]),sub_lt_self _ hr.1⟩
  have hst : s ≤ T-r := by linarith only [hr.2]
  have hm := mild_restrict_right zero_le_one hs.1 hst
    (mild_mono (P.solution w) (initial_segment ht))
  have he := heat_gronwall hst ht.2 ((sub_le_self _ hs.1).trans P.coeff.time.2)
    P.coeff.cost le_rfl hm fun x hx =>
      ⟨_,P.coeff.bound x ⟨hs.1.trans hx.1,hx.2.trans_lt ht.2⟩ (P.path w x),by simp [spatial,coef]⟩
  simpa only [growth,mul_zero,add_zero] using he

lemma smoothing (p : Model) (k : ℕ) (hL : 0 ≤ L) (hτ : τ ∈ Ioc (0:ℝ) 1) (K : ℝ) :
    ∃ M > (0:ℝ), ∀ {T : ℝ} {G : ℝ → X →L[ℝ] X}, τ < T → early p k τ L G →
      ∀ (P : Evolution p T K G) (w : X), ‖P.final w‖ ≤ M * ‖lower p k w‖ := by
  obtain ⟨C,hC,hc⟩ := successive_gain p k hL le_rfl hτ
  refine ⟨growth K*C,mul_pos (growth_pos _) hC,?_⟩
  intro T G ht hg P w
  have h₁ := hc (P.solution w) P.coeff ⟨hτ.1,ht⟩ hg τ (left_mem_Icc.mpr le_rfl)
  rw [Nat.sub_self,lower_zero] at h₁
  rw [mul_assoc]
  exact (restart_bound P w ⟨hτ.1.le,ht⟩).trans
    (mul_le_mul_of_nonneg_left h₁ (growth_pos _).le)

def clock (B : Box) (m : Family) (v : X) : X →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (X × X)).comp (derivative B m v)

lemma clock_eq (hv : Member W v) (R : Linearized W v) :
    clock B m v = timeD R := by
  rw [clock,Curvature.derivative_eq hv R]
  rfl

lemma clock_bound (hv : Member W v) (hτ : τ ∈ Ioo 0 (orbit m v).T)
    (hL : 0 ≤ L) (hg : early p k τ L (coefficient ip (orbit m v))) :
    ∃ M ≥ (0:ℝ), ∀ w, |clock B m v w| ≤ M * ‖lower p k w‖ := by
  obtain ⟨P⟩ := hv.linearized
  obtain ⟨C,hC,hc⟩ := smoothing p k hL ⟨hτ.1,hτ.2.le.trans hv.time.2⟩ (2*W.op.linear)
  let N := normal ip (orbit m v)
  let c := -(N (orbit m v).V)⁻¹
  refine ⟨|c| * (‖N‖ * C),by positivity,?_⟩
  intro w
  rw [clock_eq hv P]
  change |c * N (P.final (QCLM w))| ≤ _
  rw [abs_mul,mul_assoc,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((N.le_opNorm _).trans ?_) (abs_nonneg _)
  refine mul_le_mul_of_nonneg_left ((hc hτ.2 hg P _).trans ?_) (norm_nonneg _)
  rw [QCLM_eq_Q,lower_Q]
  exact mul_le_mul_of_nonneg_left (norm_Q_le _) hC.le

end FoldExit.Density
