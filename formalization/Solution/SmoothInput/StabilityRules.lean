module

public import Solution.SmoothInput.AwayFromZero

@[expose] public section

/-! # Algebra of uniform input estimates at a fixed rank -/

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

variable {f f' : X → ℝ → Exit} {d₁ : X → ℝ}

lemma stableAt.difference (hf : stableAt b E U f v) (hg : stableAt b E U f' v) :
    stableAt b E U (fun w t => f w t-f' w t) v := by
  intro δ hd
  filter_upwards [hf _ (half_pos hd),hg _ (half_pos hd)] with w hw hw' hu hm t ht
  exact (dist_sub_sub_le _ _ _ _).trans
    ((add_le_add (hw hu hm t ht) (hw' hu hm t ht)).trans_eq (add_halves _))

lemma stableAt.scale (hf : stableAt b E U f v) (hc : ContinuousAt d₁ v)
    (hb : ∀ t ∈ Ioo 0 E, ‖f v t‖ ≤ C) :
    stableAt b E U (fun w t => d₁ w • f w t) v := by
  intro δ hd
  have h₁ : ∀ᶠ w in 𝓝 v, ‖d₁ w‖ ≤ ‖d₁ v‖+1 :=
    hc.norm.tendsto.eventually_le_const (by linarith)
  have h₂ : Tendsto (fun w => ‖d₁ w-d₁ v‖*C) (𝓝 v) (𝓝 0) := by
    simpa using ((hc.tendsto.sub_const (d₁ v)).norm.mul_const C)
  have hp : 0 < ‖d₁ v‖+1 := by positivity
  filter_upwards [hf _ (div_pos (half_pos hd) hp),h₁,h₂.eventually_le_const (half_pos hd)]
    with w hw h₁' h₂' hu hm t ht
  rw [dist_eq_norm,show d₁ w • f w t-d₁ v • f v t =
    d₁ w • (f w t-f v t)+(d₁ w-d₁ v) • f v t by rw [smul_sub,sub_smul]; abel]
  apply le_trans (norm_add_le _ _)
  rw [norm_smul,norm_smul,← dist_eq_norm]
  have ha := mul_le_mul h₁' (hw hu hm t ht) dist_nonneg hp.le
  rw [mul_div_cancel₀ _ hp.ne'] at ha
  exact (add_le_add ha ((mul_le_mul_of_nonneg_left (hb t ht) (norm_nonneg _)).trans h₂')).trans_eq
    (add_halves _)

def contained (p : Model) (B : Box) (a : ℝ) (U : Set X) :=
  ∀ v ∈ U, avg v = B.b → (flat a,v) ∈ ball p B

lemma actual_stable (J : Upper.Context h) (q : Interval h E')
    {f : X → Input} (hc : ContinuousAt f v) (hz : f v ∈ ball p B)
    (hi : ∀ᶠ w in 𝓝 v, w ∈ U → avg w = B.b → f w ∈ ball p B) (n : ℕ) :
    stableAt B.b E' U (fun w t => actual n m t (f w)) v := by
  intro δ hd
  filter_upwards [hi,hc.eventually (uniform_input J q hz hd)] with w hu hw hs hm
  exact hw (hu hs hm) n

lemma normalized_stable (J : Upper.Context h) (q : Interval h E') (hu : contained p B a U)
    (hv : (flat a,v) ∈ ball p B) (hn : 0 < energy p n v) :
    stableAt B.b E' U (fun w => normalized p n m (flat a,w)) v := by
  have ht (k : ℕ) := actual_stable J q (f:=fun w => (flat a,w))
    (by fun_prop) hv (Eventually.of_forall hu) k
  apply (ht 0 |>.difference (ht n)).scale (d₁:=fun w => (energy p n w)⁻¹)
    (C:=2*(2*B.b+ip.R_inc+ip.R_inc))
  · exact (continuous_omega h.hh n).continuousAt.inv₀ hn.ne'
  intro t ht'
  have hd (k : ℕ) := (Estimate.norm_le _).trans (Upper.crude_exit h k hv (q.param ht'))
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hd _) (hd _))

end FoldExit.SmoothInput
