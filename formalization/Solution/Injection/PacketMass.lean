module

public import Solution.Injection.PacketMotion

@[expose] public section

/-! # Control of perturbations and free heat amplitudes by an integrable envelope -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Injection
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

def activity (p : Model) (m : Family) (x y : Input) (ε : ℝ) (k : ℕ) (Z : ℝ → ℝ) (t : ℝ) :=
  component p k (restU p m x y ε) t + component p k (restV p m x y ε) t + Z t

lemma Motion.activity_majorant (H : Motion h x y ε T) (k : ℕ) (hz : Majorant T Z) :
    Majorant T (activity p m x y ε k Z) :=
  ((majorant_norm H.free.1.2.1 p k).plus (majorant_norm H.free.2.1.2.1 p k)).plus hz

lemma activity_le (hz : boundsHeat p x y k ε T Z) (ht : t ∈ Icc 0 T) :
    component p k (du m x y ε) t + component p k (dv m x y ε) t ≤ activity p m x y ε k Z t := by
  unfold activity restU restV
  linarith only [component_split p k 1 (initialU p x y) (du m x y ε) t,
    component_split p k ε (initialV p x y) (dv m x y ε) t,hz.2 t ht]

lemma Motion.activity_mass (H : Motion h x y ε T) (hk : k ≤ p.h-1+2)
    (hz : boundsHeat p x y k ε T Z) :
    mass ε T (activity p m x y ε k Z) ≤
      (integralCost (dissipation p B.b) h.L + 1) * mass ε T Z := by
  unfold activity
  rw [mass_add _ H.time ((majorant_norm H.free.1.2.1 p k).plus (majorant_norm H.free.2.1.2.1 p k))
    hz.1,add_mul,one_mul]
  exact add_le_add (H.rest_mass hk hz) le_rfl

def residualCost (K γ L : ℝ) := 2 * gainFactor K γ L + 4 * slowCost γ L

lemma residualCost_pos (hK : Gain K) (hγ : 0 < γ) (hL : 0 < L) : 0 < residualCost K γ L :=
  add_pos (mul_pos (by norm_num) (gainFactor_pos hK hγ hL)) (mul_pos (by norm_num) (slowCost_pos hγ hL))

lemma Perturbation.energy_error (P : Perturbation h x y ε T fast H n j α) (hK : Gain K)
    (ht : t ∈ Icc 0 T) :
    component p 1 (restU p m x y ε) t + component p 1 (restV p m x y ε) t ≤
      residualCost K (dissipation p B.b) h.L * (height p H n α / Real.sqrt (q p n)) := by
  have hf := P.fast_error hK (k:=1) (by omega) ht
  have hg := P.slow_error (k:=0) (by omega) ht
  have hd := duration_decay P.large fast ⟨P.param.1,P.unit⟩
  refine (add_le_add hf (hg.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hd (waveSize_nn _ _ _ _ P.amp))
      (slowCost_pos h.W.slope h.W.bound.pos).le))).trans_eq ?_
  simp only [waveSize,pow_zero,Real.sqrt_one,div_one,pow_one,residualCost]
  ring

def energyEnvelope (p : Model) (m : Family) (x y : Input) (ε : ℝ)
    (fast : Bool) (H n : ℕ) (α : ℝ) := activity p m x y ε 1
      (envelope p n (speed fast ε) (waveSize p H n 0 α))

lemma Perturbation.energy_mass (P : Perturbation h x y ε T fast H n j α) :
    mass ε T (energyEnvelope p m x y ε fast H n α) ≤
      (integralCost (dissipation p B.b) h.L + 1) * (2 * height p H n α * duration p n fast ε) := by
  obtain ⟨hz,hm⟩ := P.budget 0
  refine (P.toMotion.activity_mass (by omega) hz).trans (mul_le_mul_of_nonneg_left ?_
    (add_nonneg (integralCost_pos h.W.slope h.W.bound.pos.le).le zero_le_one))
  simpa only [waveSize,pow_zero,Real.sqrt_one,div_one] using hm

end FoldExit.Injection
