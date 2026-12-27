module

public import Solution.Memory.FrozenIntegral

@[expose] public section

/-! # Quantitative first-mode signal in the prescribed memory -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Memory
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Inner FoldExit.AiryPole FoldExit.AiryAsymp MeasureTheory
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {n : ℕ} {g : Chart}
    {z : Contact} {x x' : Input} {u u' : Exit} {v w w' : X} {E : ℝ} {F₀ : PassageBox ip B m E}
variable {a b s t r T d c K L M δ ε : ℝ} {y y' W W' : ℝ → X} {ξ ξ' h i : X}
    {D : LagBall ip} {S : StripData ip D B.b} {J : LagRates} {q₀ : ℝ} {A : OperatorWindow ip}

def recordDiff (p : Model) (m : Family) (x x' : Input) (y y' : ℝ → X) :=
  memoryValue p 0 (m.graph 0) x y-memoryValue p 0 (m.graph 0) x' y'

lemma initial_signal (H : LinearFeedback p) (L : LayerBox ip B m E)
    (hc : 2*center p B.b ≤ -Real.sqrt B.b) (h : SignalPair p B m x x' a s)
    (hx : x ∈ ball p B) (hx' : x' ∈ ball p B)
    (hy : FirstCorrection ip m 0 x y W w) (hy' : FirstCorrection ip m 0 x' y' W' w') :
    ‖recordDiff p m x x' y y' - a • ((decay p B.b)⁻¹ • first)‖ ≤ a*(4*forceFactor H*B.b) := by
  have hb := L.window.hb.1
  have hpair := frozen_pair L h hx hx' hy.frozenPath hy'.frozenPath
  obtain ⟨hi,he⟩ := linear_integral (decay_pos H hb hc) a
  unfold recordDiff memoryValue
  rw [← he,← integral_sub' hy.integrable hy'.integrable,
    ← integral_sub (hy.integrable.sub hy'.integrable) hi]
  refine (memory_decay (half_pos (Real.sqrt_pos.mpr hb)) le_rfl ?_).trans
    (integrated_error hb h.fast h.fastSize (show 0 ≤ forceFactor H by unfold forceFactor; positivity))
  intro t ht
  simp only [Pi.sub_apply,trace_difference H h.common]
  exact (projected_error _ _ _ _ _).trans (hpair.difference H hb hc ht)

lemma initial_avg (H : LinearFeedback p) (h : x.2 = x'.2)
    (hy : FirstCorrection ip m 0 x y W w) (hy' : FirstCorrection ip m 0 x' y' W' w') :
    avg (recordDiff p m x x' y y') = 0 := by
  change avgCLM (recordDiff p m x x' y y') = 0
  rw [recordDiff,memoryValue,memoryValue,← integral_sub' hy.integrable hy'.integrable,
    ← ContinuousLinearMap.integral_comp_comm _ (hy.integrable.sub hy'.integrable)]
  apply integral_eq_zero_of_ae
  filter_upwards with t
  simp only [Pi.sub_apply,trace_difference H h]
  change avg (Q (y t-y' t)) = 0
  simp [avg,Q_apply]

end FoldExit.Memory
