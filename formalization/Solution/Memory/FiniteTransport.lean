module

public import Solution.Memory.VariationTransport

@[expose] public section

/-! # Small change from free heat transport up to first contact -/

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

def travel (K b : ℝ) := 4*Real.sqrt (2*b)*K

lemma travel_limit (K : ℝ) : Tendsto (travel K) (𝓝[>] 0) (𝓝 0) := by
  have hi : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  unfold travel
  simpa only [mul_zero,Real.sqrt_zero,zero_mul] using (((hi.const_mul 2).sqrt).const_mul 4).mul_const K

lemma travel_small (hk : 0 ≤ K) (ht : T ≤ 2*b) (h : travel K b ≤ 1) :
    2*Real.sqrt T*K ≤ 1/2 := by
  have h₁ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht) hk
  unfold travel at h
  linarith only [h,h₁]

lemma ShortFlow.travel (h : ShortFlow p T K ξ W y) (ht : T ≤ 2*b)
    (hw : Tendsto (fun d => y (T-d)) (𝓝[>] (0:ℝ)) (𝓝 w)) :
    ‖w-heat p T ξ‖ ≤ travel K b*‖ξ‖ :=
  (h.endpoint hw).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht) (by norm_num)) h.rate) (norm_nonneg _))

lemma finite_transport (L : LayerBox ip B m E) (hx : x ∈ ball p B)
    (h : x.2 = x'.2) (ha : travel (2*A.linear) B.b ≤ 1)
    (hy : FirstCorrection ip m 0 x y W w) (hy' : FirstCorrection ip m 0 x' y' W' w') :
    let z := contact p 0 m x
    let I := recordDiff p m x x' y y'
    ‖w-w'-heat p z.T I‖ ≤ travel (2*A.linear) B.b*‖I‖ := by
  intro z I
  have hc := L.window.charts 0
  rw [L.window.graph] at hc
  have e := L.window.entry 0 x hx (E/2) ⟨half_pos L.window.hE,half_lt_self L.window.hE⟩
  have hp : 0 ≤ 2*A.linear := mul_nonneg (by norm_num) A.linear_pos.le
  have hf : ShortFlow p z.T (2*A.linear) I (variationGap ip z W W') (fun t => W t-W' t) := by
    refine ⟨e.red.red.1,hp,travel_small hp e.red.hi ha,gap_path h hy hy',?_⟩
    intro t ht
    rw [gap_apply]
    exact e.linear_estimate hc A ht (proj_zero _)
  exact hf.travel e.red.hi (gap_limit h hy hy')

end FoldExit.Memory
