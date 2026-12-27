module

public import Solution.Memory.SpeedPairing

public section

/-! # Relative errors under small-time heat transport -/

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
variable {fc : FoldChartParams p} {U : ℝ} {j : ℕ}
variable {H : LinearFeedback p} {ι : Type} {l : Filter ι}

lemma close_limit {f k : ι → X} {e : ι → ℝ}
    (hf : Tendsto f l (𝓝 v)) (he : Tendsto e l (𝓝 0))
    (h : ∀ i, ‖k i-f i‖ ≤ e i) : Tendsto k l (𝓝 v) := by
  have hn : Tendsto (fun i => k i-f i) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) h he
  simpa only [sub_add_cancel,zero_add] using hn.add hf

lemma heat_limit (p : Model) {f : ι → X} {T : ι → ℝ}
    (hf : Tendsto f l (𝓝 v)) (ht : Tendsto T l (𝓝 0)) (hp : ∀ i, 0 ≤ T i) :
    Tendsto (fun i => heat p (T i) (f i)) l (𝓝 v) := by
  have hT : Tendsto T l (𝓝[≥] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hp⟩
  have h := ((continuousOn_heat p v) 0 (show (0:ℝ) ≤ 0 from le_rfl)).tendsto.comp hT
  rw [heat_zero] at h
  refine close_limit h (tendsto_iff_norm_sub_tendsto_zero.mp hf) ?_
  exact fun i => heat_difference _ (hp i) _ _

lemma divide_error (ha : 0 < a) (he : ‖v-w‖ ≤ d) :
    ‖a⁻¹ • v-a⁻¹ • w‖ ≤ a⁻¹*d := by
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha)]
  exact mul_le_mul_of_nonneg_left he (by positivity)

lemma normalize_error (ha : 0 < a) (he : ‖v-a • w‖ ≤ a*d) :
    ‖a⁻¹ • v-w‖ ≤ d := by
  simpa only [inv_smul_smul₀ ha.ne',inv_mul_cancel_left₀ ha.ne'] using divide_error ha he

lemma normalize_transport (p : Model) (ha : 0 < a) (ht : 0 ≤ T)
    (h : ‖v-heat p T w‖ ≤ K*‖w‖) :
    ‖a⁻¹ • v-heat p T (a⁻¹ • w)‖ ≤ K*‖a⁻¹ • w‖ := by
  rw [← heatCLM_eq_heat p T ht,map_smul,heatCLM_eq_heat,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr ha),mul_left_comm]
  exact divide_error ha h

lemma transport_limit (p : Model) {f k : ι → X} {T a e : ι → ℝ}
    (ht : Tendsto T l (𝓝 0)) (hp : ∀ i, 0 ≤ T i) (ha : ∀ i, 0 < a i)
    (hf : Tendsto (fun i => (a i)⁻¹ • f i) l (𝓝 v)) (he : Tendsto e l (𝓝 0))
    (h : ∀ i, ‖k i-heat p (T i) (f i)‖ ≤ e i*‖f i‖) :
    Tendsto (fun i => (a i)⁻¹ • k i) l (𝓝 v) := by
  have hb := he.mul hf.norm
  rw [zero_mul] at hb
  exact close_limit (heat_limit p hf ht hp) hb fun i => normalize_transport _ (ha i) (hp i) (h i)

end FoldExit.Memory
