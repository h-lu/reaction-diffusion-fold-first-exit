module

public import Solution.Accuracy.FastBall

@[expose] public section

/-! # Residual divergence for an unbounded initial-tail scale -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Accuracy
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
variable {p : Model} {B : Box} {m : Family} {o : Obs} {d i j k n : ℕ}
    {C c E ε s t : ℝ} {a b e τ : ℕ → ℝ} {N : ℕ → ℕ}
    {f g : ℕ → Input → ℝ} {K : Set Input} {x : Input}
variable {U : Set ↥(ball p B)} {V : Set ↥U} {κ : ℕ → ℕ}

def initialError (p : Model) (N : ℕ → ℕ) (j i : ℕ) (x : Input) :=
  tail p (N i) j * |x.1 (N i)|

lemma initial_failure (hr : 0 < B.r) (hd : 0 < B.δ) (hτ : Tendsto τ atTop (𝓝[>] 0))
    (hb : ¬ boundedRatio (fun i => tail p (N i) j) τ) :
    residual p B (initialError p N j) τ := by
  obtain ⟨κ,hκ,hu⟩ := unbounded hτ hb
  refine residual_of_exceeds (fast_open p B) (fast_nonempty hr hd) hτ
    (Eventually.of_forall fun i => ?_) (exceeds_of_local hκ hu ?_)
  · exact (continuous_const.mul (((coordCLM (N i)).continuous.comp continuous_fst).abs)).continuousOn
  intro V ho hn
  obtain ⟨c,hc,h⟩ := fast_coordinate ho hn
  refine ⟨c,hc,Eventually.of_forall fun i => ?_⟩
  obtain ⟨x,hx,h'⟩ := h (N (κ i))
  refine ⟨x,hx,?_⟩
  rw [mul_comm c]
  exact mul_le_mul_of_nonneg_left h' (tail_pos p _ _).le

theorem tail_failure (hh : 1 ≤ p.h) (hr : 0 < B.r) (hd : 0 < B.δ) (hj : j ≤ 1)
    (hu : realizes p B m E) (hn : Tendsto N atTop atTop) (he : Tendsto e atTop (𝓝[>] 0))
    (hτ : Tendsto τ atTop (𝓝[>] 0)) (hb : ¬ boundedRatio (fun i => tail p (N i) j) τ) :
    residual p B (fun i => sync p (N i) m j (e i)) τ := by
  refine residual_mono (initial_failure hr hd hτ hb) hτ ?_
  filter_upwards [hn.eventually (eventually_ge_atTop 1),he.eventually (Ioo_mem_nhdsGT hu.1)]
    with i hi hi' x hx
  rw [initialError]
  exact sync_coordinate hh hu hx hi' hi hj

end FoldExit.Accuracy
