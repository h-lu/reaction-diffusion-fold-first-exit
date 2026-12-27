module

public import Solution.Inner.NormalEnergy

public section

/-! # Comparison with the stable elliptic solution at contact -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {fc : FoldChartParams p} {ip : IncomingParams p} {n : ℕ}
    {g : Chart} {s t e a b K Y M C d : ℝ} {u v w y V W : X} {z : Contact} {r : Run}

lemma stable_test {F G : X} (ha : avg v = 0) (hw : avg w = 0)
    (hv : lap p v (u-F)) (hl : lap p w (-G))
    (hfg : ‖F-G‖ ≤ μ p 1/2 * ‖v-w‖ + d) :
    inner ℝ u (v-w) ≤ -(μ p 1/2)*‖v-w‖^2 + d*‖v-w‖ := by
  have he : avg (v-w) = 0 := by
    change avg v-avg w = 0
    rw [ha,hw,sub_zero]
  have hh := lap_rescale hv hl 1
  rw [one_smul,one_smul,show u-F- -G = u-(F-G) by abel] at hh
  exact normal_energy he hh hfg

lemma frozen_test (h : Frame ip n z b)
    (h₁ : avg v = 0) (h₂ : avg w = 0) (hv : lap p v (u-y))
    (hw : lap p w (-drift p n (buildChart ip.rp.fc n) z b -
      stable p n (buildChart ip.rp.fc n) z b w))
    (he : ‖y - (drift p n (buildChart ip.rp.fc n) z b +
      stable p n (buildChart ip.rp.fc n) z b v)‖ ≤ d) :
    inner ℝ u (v-w) ≤ -(μ p 1/2)*‖v-w‖^2 + d*‖v-w‖ := by
  let g := buildChart ip.rp.fc n
  let f := drift p n g z b
  let L := stable p n g z b
  change lap p w (-f - L w) at hw
  rw [show -f - L w = -(f+L w) by abel] at hw
  refine stable_test h₁ h₂ hv hw ?_
  rw [add_comm (_ * _)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (f + L v) _).trans (add_le_add he ?_)
  rw [add_sub_add_left_eq_sub]
  exact h.operator v w

lemma normal_decay {U : ℝ → X} (hp : 0 < p.L) (hst : s ≤ t) (hd : 0 ≤ d)
    (hc : ContinuousOn U (Icc s t))
    (h : ∀ x ∈ Ioc s t, ∃ V, HasDerivWithinAt U V (Iic x) x ∧
      inner ℝ V (U x-w) ≤ -(μ p 1/2)*‖U x-w‖^2 + d*‖U x-w‖) :
    ‖U t-w‖ ≤ Real.exp (-(μ p 1/2)*(t-s))*‖U s-w‖ + d/(μ p 1/2) := by
  have hh := moving_barrier (q := fun _ => w) hst (half_pos (mu_pos hp one_pos))
    hd le_rfl hc continuousOn_const (fun _ _ => Eventually.of_forall fun _ => by simp) h
  rwa [add_zero] at hh

end FoldExit.Inner
