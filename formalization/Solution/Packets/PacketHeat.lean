module

public import Solution.Packets.Beating

@[expose] public section

/-! # Heat evolution at the inverse eigenvalue time scale -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Packets
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Sensitivity FoldExit.Sampling FoldExit.Separation
variable {W : Domain ip B m} {J : Upper.Context h} {lam : Option ℝ} {hl : 0 < p.L}
  {z z' : ℕ → X} {uₙ : ℕ → X} {T M E' σ : ℝ} {R : ℕ → X → ℝ → Exit}
open FoldExit.SmoothInput
variable {D₁ : Box} {τ : ℕ → ℝ}
open FoldExit.Homogeneous FoldExit.Dual
variable {A D L : ℝ} {f f' : ℝ → X} {ι : Type} {l₀ : Filter ι}

lemma shifted_rate (hl : 0 < p.L) (j : ℕ) :
    Tendsto (fun n => μ p (n+j) / μ p n) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (j:ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := ((tendsto_const_nhds (x := (1:ℝ))).add h).pow 2
  rw [add_zero,one_pow] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp := Real.pi_pos
  unfold μ
  push_cast
  field_simp

def driftRate (p : Model) (n j : ℕ) (s : ℝ) :=
  Real.exp (-(μ p (n+j) / μ p n) * s)

def pulse (p : Model) (n j : ℕ) (s : ℝ) :=
  packet p n j (Real.exp (-s)) (driftRate p n j s)

lemma drift_limit (hl : 0 < p.L) (j : ℕ) (s : ℝ) :
    Tendsto (fun n => driftRate p n j s) atTop (𝓝 (Real.exp (-s))) := by
  simpa only [driftRate,neg_mul,one_mul] using ((shifted_rate hl j).neg.mul_const s).rexp

lemma drift_bound (hl : 0 < p.L) (hn : 0 < n) (j : ℕ) (hs : 0 ≤ s) :
    |driftRate p n j s| ≤ Real.exp (-s) := by
  rw [driftRate,abs_of_pos (Real.exp_pos _),Real.exp_le_exp,neg_mul,neg_le_neg_iff]
  exact le_mul_of_one_le_left hs ((one_le_div (mu_pos hl hn)).mpr (mu_mono p (by omega)))

lemma heat_tone (p : Model) (n : ℕ) (ht : 0 ≤ t) :
    heat p t (tone p n) = Real.exp (-μ p n * t) • tone p n := by
  ext i
  rw [heat_apply p _ ht]
  simp only [tone,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,axis_apply]
  split
  · subst i; rfl
  simp

lemma heat_wave (hh : 1 ≤ p.h) (ht : 0 ≤ t) :
    heat p t (down p (wave p H n j α)) = height p H n α •
      packet p n j (Real.exp (-μ p n*t)) (Real.exp (-μ p (n+j)*t)) := by
  rw [wave_down hh,packet,one_smul,one_smul,← heatCLM_eq_heat p t ht,map_smul,
    map_add,heatCLM_eq_heat,heatCLM_eq_heat,heat_tone p n ht,heat_tone p (n+j) ht,packet]

lemma heat_pulse (hl : 0 < p.L) (hh : 1 ≤ p.h) (hn : 0 < n) (hs : 0 ≤ s) :
    heat p (s / μ p n) (down p (wave p H n j α)) = height p H n α • pulse p n j s := by
  have hp := mu_pos hl hn
  rw [heat_wave hh (div_nonneg hs hp.le),pulse,driftRate,
    show -μ p n*(s/μ p n) = -s by field_simp]
  rw [show -μ p (n+j) * (s / μ p n) = -(μ p (n+j)/μ p n)*s by ring]

end FoldExit.Packets
