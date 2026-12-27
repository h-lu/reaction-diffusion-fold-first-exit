module

public import Solution.Inner.PhysicalWindow

@[expose] public section

/-! # Uniform error after freezing the fast reaction at the slow contact -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t θ M C d K : ℝ} {n : ℕ} {x : Input} {z : Contact} {r : Run} {v w : X}
variable {a b s Y : ℝ} {V : X} {A : OperatorWindow ip} {H : SpatialWindow ip}
open FoldExit.AiryPole FoldExit.AiryAsymp
variable {R σ L U P : ℝ} {ψ : X}
variable {T : ℝ}
variable {N : ℝ} {q : ScalarData} {g : Chart}

lemma Actual.freeze_speed {u : X} (h : Actual ip n e u v V Y) (q : Frame ip n z (avg u))
    (H : SurfaceBounds ip.rp.fc K) (A : OperatorWindow ip) :
    |avg (F p n e u v)-speed p n (buildChart ip.rp.fc n) (avg u) z.v| ≤
      A.Fbound*(e*(1+Y)+K*‖v-z.v‖) := by
  let g := buildChart ip.rp.fc n
  have hg := (H.pair n (a := avg u) (b := avg u) (hist_mem.mp (domain_hist h.path))
    (hist_mem.mp (domain_hist q.valid)) (d := ‖v-z.v‖) (by simp [Prod.norm_def])).1
  have hp := h.param.1
  have hk := le_mul_of_one_le_left (norm_nonneg (v-z.v)) H.one
  have hy := h.norm_pos
  have he := le_mul_of_one_le_right hp.le (le_add_of_nonneg_right hy)
  refine (lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0)
    (F p n e u v-F p n 0 (g.U (avg u) z.v) z.v) 0).trans ?_
  refine (reaction_lip (A.fast n) (joint_mem
    (show |e| < ip.R_inc by rw [abs_of_pos hp]; exact h.param.2) h.fast h.slow)
    (joint_zero_mem q.fast q.slow)).trans (mul_le_mul_of_nonneg_left ?_ A.hF.le)
  simp only [Prod.mk_sub_mk,Prod.norm_def,sub_zero,Real.norm_eq_abs,abs_of_pos hp]
  exact max_le (he.trans (le_add_of_nonneg_right ((norm_nonneg _).trans hk)))
    (max_le ((norm_sub_le_norm_sub_add_norm_sub _ (g.U (avg u) v) _).trans
      (add_le_add (h.size.trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left zero_le_one) hp.le)) hg)) (hk.trans (le_add_of_nonneg_left
          (by positivity))))

def flightCost {b : ℝ} (S : StripData ip D b) (J : LagRates) (ρ M : ℝ)
    (A : OperatorWindow ip) (U : ℝ) := A.Fbound*((1+S.Y)+U*slowSize S J ρ M A)

def frozenSpeed (p : Model) (n : ℕ) (g : Chart) (z : Contact) (b : ℝ) :=
  speed p n g (critical g z+b) z.v

lemma Window.flight_error (h : Window S J q₀ n e x z r H A a M)
    (hs : SurfaceBounds ip.rp.fc U) (ht : observedTime z r e a t) :
    let g := buildChart ip.rp.fc n
    |deriv (offset g z r) t-frozenSpeed p n g z (offset g z r t)| ≤
      flightCost S J B.ρ M A U*a^60 := by
  intro g
  obtain ⟨hn,_,_,hf,hv,hd⟩ := h.physical_data ht
  obtain ⟨V,hu,_⟩ := h.actual hn
  have he : e ≤ a^60 := h.powers.parameter.trans_le (h.powers.order (by decide))
  rw [show deriv (offset g z r) t = _ from hd.deriv,frozenSpeed,
    show critical g z+offset g z r t=avg (r.u t) by unfold offset; ring]
  refine (hu.freeze_speed hf hs A).trans ?_
  have hg := mul_le_mul_of_nonneg_right he (add_nonneg zero_le_one hu.norm_pos)
  have hh := mul_le_mul_of_nonneg_left hv (zero_le_one.trans hs.one)
  exact (mul_le_mul_of_nonneg_left (add_le_add hg hh) A.hF.le).trans_eq (by unfold flightCost; ring)

end FoldExit.Inner
