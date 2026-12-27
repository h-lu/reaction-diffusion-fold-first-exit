module

public import Solution.Tails.CompactClocks

public section

/-! # Localizing both components while the elapsed slow time is small -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.LocalFlow
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity MeasureTheory
variable {p : Model} {k i j n N : ℕ} {d s t T C L A K M R e : ℝ}
    {w y : X} {u v f g : ℝ → X}
variable {a : ℝ}
open FoldExit.Inner
variable {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
  {J : LagRates} {q₀ E : ℝ} {x : Input} {r : Run} {z : Contact} {m : Family}
open FoldExit.Smoothing
variable {l : ℕ} {b β θ : ℝ}
variable {φ : Reaction} {w' y' : X} {e' : ℝ}
variable {U : Set Input} {δ : ℝ}
open FoldExit.Tails
variable {γ α c d₀ : ℝ} {r' : Run}

lemma radius_small (Y : LayerScale S J B.ρ δ) : 4*Y.r < δ := by
  have hp : 0 < 4*Y.r := by have := Y.hr; positivity
  have hv : ‖flat (4*Y.r)‖ = 4*Y.r := by rw [Spectral.norm_flat,abs_of_pos hp]
  have h₁ : ‖flat (4*Y.r) - flat 0‖ ≤ 4*Y.r := by rw [flat_zero,sub_zero,hv]
  have h₂ : ‖flat (4*Y.r)‖ < ip.R_inc := by linarith only [hv,Y.small,ip.hR_inc_pos]
  have he := (Y.localize _ _ h₂ h₁).close 0
    (by constructor <;> linarith only [ip.rp.fc.fb.hL])
  rwa [Spectral.value_flat,sub_zero,abs_of_pos hp] at he

lemma layer_proximity (Y : LayerScale S J B.ρ δ) (h : Entry S J q₀ n e x z r)
    (hh : 1 ≤ p.h) (hx : x ∈ ball p B) (hr : B.r ≤ Y.d) (hd : B.δ ≤ Y.d)
    (he : e < Y.d) (ht : 0 ≤ t) (hs : e*t ≤ Y.d) :
    t ≤ r.t ∧ ‖r.u t - flat (center p B.b)‖ ≤ δ ∧ ‖r.v t - flat B.b‖ ≤ δ := by
  let T := Y.d/e
  have hp : 0 < T := div_pos Y.hd h.he.1
  have hT : e*T ≤ Y.d := (mul_div_cancel₀ _ h.he.1.ne').le
  have ht' : t ∈ Icc 0 T := ⟨ht,(le_div_iff₀' h.he.1).mpr hs⟩
  have hi := h.layer_input Y hh hx hr hd
  have hle := h.layer_time Y he hT
  have hu := (h.layer_window Y hi he hp hT t ht').2.1
  have hv := mild_slow_flat (ip:=ip) (b:=B.b) ⟨h.he.1.le,h.he.2.le.trans S.hsafe⟩
    (h.stopped.mild hle).2 (fun s hs => h.small_fields s ⟨hs.1,hs.2.trans hle⟩) ht'
  have hv' := hv.trans ((add_le_add hi.close (mul_le_mul_of_nonneg_right hs
    (slowSize_pos ip).le)).trans Y.slow)
  have hr' := radius_small Y
  exact ⟨ht'.2.trans hle,by linarith only [hu,hr',Y.hr],by linarith only [hv',hr',Y.hr]⟩

lemma low_norm (hn : 0 < n) (hw : ‖w‖ ≤ A) (p : Model) (k : ℕ) :
    Sob p k (proj n w) (Real.sqrt (q p n ^ k)*A) := by
  have hp := (norm_nonneg _).trans hw
  refine ⟨by positivity,fun N => ?_⟩
  have hq := pow_nonneg (q_pos p n).le k
  rw [mul_pow,Real.sq_sqrt hq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((sob_zero (p:=p)).mpr hw |>.finite N) hq)
  rw [weights,weights,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [pow_zero,one_mul,proj_apply]
  split
  · exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (q_pos _ _).le (q_mono _ (show i ≤ n by omega)) k) (sq_nonneg _)
  rw [zero_pow (by norm_num : 2 ≠ 0),mul_zero]
  exact mul_nonneg hq (sq_nonneg _)

lemma local_sob (hn : 0 < n) (hw : ‖w-flat b‖ ≤ δ) (hh : Sob p k (high n w) A) :
    Sob p k (w-flat b) (Real.sqrt (q p n ^ k)*δ + A) := by
  have hf : high n (w-flat b) = high n w := by
    rw [high,← projCLM_eq_proj,map_sub,projCLM_eq_proj,projCLM_eq_proj,proj_flat,high]
    abel
  rw [← hf,high] at hh
  simpa only [add_sub_cancel] using sob_add (low_norm hn hw p k) hh

lemma down_tail (hh : 1 ≤ p.h) (hw : ‖w-flat b‖ ≤ A) (N : ℕ) :
    Sob p (p.h-1) (high N (down p w)) A := by
  rw [high_down hh]
  have hb := high_norm N (w-flat b)
  have he : highMap N (flat b) = 0 := by rw [high_apply,high,proj_flat,sub_self]
  rw [← high_apply,map_sub,he,sub_zero,high_apply] at hb
  exact (sob_down hh _).mono (hb.trans hw)

end FoldExit.LocalFlow
