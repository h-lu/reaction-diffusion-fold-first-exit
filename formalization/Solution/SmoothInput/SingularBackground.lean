module

public import Solution.SmoothInput.FastTailOrders

public section

/-! # Rapid decay of the error on the small parameter side -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.SmoothInput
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
variable {U : Set X} {F : ℕ → X → ℝ → Exit}
variable {A : Airy} {D : ℕ → Input → Exit} {Y : ℝ} {r₁ r₂ : Run}
variable {H₀ : ℕ} {P : ℝ → Exit}
open FoldExit.Tails
variable {Z : Contact} {n₀ : ℕ}

lemma singular_background (J : Upper.Context h) (hx : x ∈ ball p B)
    (hu : regularData p x) (ht : LocalFlow.tiny p B.b b x) (l : ℕ) :
    ∃ M > (0:ℝ), ∃ s > (0:ℝ), ∀ᶠ n in atTop, ∀ ε ∈ Ioo 0 s,
      ‖actual 0 m ε x-actual n m ε x‖ ≤ M/q p n^l := by
  obtain ⟨C,hc,hb⟩ := smooth_clocks h hx hu (p.h-1) l
  obtain ⟨K,hk,hv⟩ := Upper.valid_eventually h J.box J.space J.op l
  obtain ⟨s,hs,hs'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' h.H.hE).mp hv
  refine ⟨K*(2*C+1),by positivity,s,hs,?_⟩
  filter_upwards [Leakage.large_eventually ip.rp.fc.fb.hL,eventually_gt_atTop 0]
    with n hn hn' ε he
  have ha := hs' he
  let P := ha.paths hn (div_nonneg hc.le (pow_nonneg (q_pos p n).le l))
    (hb n hn') (x:=x) ⟨rfl,hx⟩ ht (smooth_amplitude p I n l hc ⟨he.1,ha.unit⟩)
  rw [norm_sub_rev,mul_div_assoc]
  exact (Estimate.norm_le _).trans (ha.bound P).1

end FoldExit.SmoothInput
