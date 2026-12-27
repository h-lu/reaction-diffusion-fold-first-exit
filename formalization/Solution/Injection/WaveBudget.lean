module

public import Solution.Injection.WaveEnvelope

@[expose] public section

/-! # Fast and slow wave amplitudes and their integrated bounds -/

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

def speed (fast : Bool) (ε : ℝ) := if fast then 1 else ε
def duration (p : Model) (n : ℕ) (fast : Bool) (ε : ℝ) :=
  if fast then ε/μ p n else 1/μ p n

lemma speed_pos (fast : Bool) (he : 0 < ε) : 0 < speed fast ε := by
  cases fast <;> simp [speed,he]

lemma duration_range (hm : 1 ≤ μ p n) (fast : Bool) (he : ε ∈ Ioc 0 1) :
    duration p n fast ε ∈ Ioc 0 1 := by
  have h := one_pos.trans_le hm
  cases fast
  · exact ⟨div_pos one_pos h,div_le_one_of_le₀ hm h.le⟩
  exact ⟨div_pos he.1 h,div_le_one_of_le₀ (he.2.trans hm) h.le⟩

lemma duration_mass (hm : 0 < μ p n) (fast : Bool) (he : 0 < ε) (ha : 0 ≤ A) (T : ℝ) :
    mass ε T (envelope p n (speed fast ε) A) ≤ A * duration p n fast ε := by
  refine (envelope_mass hm he (speed_pos fast he) ha T).trans_eq ?_
  cases fast <;> simp only [speed,duration,Bool.false_eq_true,ite_false,ite_true] <;> field_simp

lemma pair_initial (hh : 1 ≤ p.h) :
    initialU p x (addPair p fast H n j α x) = (if fast then down p (wave p H n j α) else 0) ∧
    initialV p x (addPair p fast H n j α x) = (if fast then 0 else down p (wave p H n j α)) := by
  cases fast <;> simp [initialU,initialV,addPair,← downCLM_eq_down hh,map_add]

lemma pair_envelope (hh : 1 ≤ p.h) (hn : 0 < n) (he : 0 < ε)
    (ha : ‖lower p k (down p (wave p H n j α))‖ ≤ A) :
    boundsHeat p x (addPair p fast H n j α x) k ε T (envelope p n (speed fast ε) A) := by
  refine ⟨envelope_majorant _ _ _ _ ((norm_nonneg _).trans ha),?_⟩
  intro t ht
  rw [(pair_initial hh).1,(pair_initial hh).2]
  have hw := omitted_heat (speed_pos fast he).le ht.1 (wave_omitted hh hn) ha
  cases fast
  · simp only [Bool.false_eq_true,ite_false,← heatCLM_eq_heat p _ (mul_nonneg zero_le_one ht.1),
      map_zero,norm_zero,zero_add]
    exact hw
  simp only [ite_true,← heatCLM_eq_heat p _ (mul_nonneg he.le ht.1),map_zero,norm_zero,add_zero]
  exact hw

end FoldExit.Injection
