module

public import Solution.Injection.ShortSmoothing

public section

/-! # One derivative gained by the fast residual on the whole interval -/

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

lemma Motion.fast_gain (H : Motion h x y ε T) (hK : Gain K)
    (hk : k+1 ≤ p.h-1+2) (hz : boundsHeat p x y (k+1) ε T Z)
    (ha : 0 ≤ A) (hm : mass ε T Z ≤ A) (hb : ∀ s ∈ Icc 0 T, Z s ≤ A)
    (ht : t ∈ Icc 0 T) :
    component p k (restU p m x y ε) t ≤ gainFactor K (dissipation p B.b) h.L * A := by
  have hγ := h.W.slope
  have hL := h.W.bound.pos
  have h₁ := fastCost_pos hγ hL
  have h₂ := slowCost_pos hγ hL
  have h₃ := forcingCost_pos hγ hL.le
  have h₄ := sourceCost_pos hγ hL
  have hd := H.forced hk hz
  have hu {s : ℝ} (hs : s ∈ Icc 0 T) := H.rest_fast hk hz ha hm hb hs
  refine le_trans (short_gain hK ht (mul_nonneg h₁.le ha) (mul_nonneg h₄.le ha)
    hd.fast hd.cont ?_ (fun s hs => hu hs)) (le_of_eq (by unfold gainFactor; ring))
  intro s hs
  refine (unshifted hγ _ _ (restU p m x y ε s) _).trans
    ((add_le_add (hd.fastBound s hs) (mul_le_mul_of_nonneg_left (hu hs) hγ.le)).trans ?_)
  have hv := (H.rest_slow hk hz hs).trans (mul_le_mul_of_nonneg_left hm h₂.le)
  refine (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (hu hs) (half_pos hγ).le) (mul_le_mul_of_nonneg_left hv hL.le))
    (mul_le_mul_of_nonneg_left (hb s hs) h₃.le)) le_rfl).trans_eq ?_
  unfold sourceCost; ring

end FoldExit.Injection
