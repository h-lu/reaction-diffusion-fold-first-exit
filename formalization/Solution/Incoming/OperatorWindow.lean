module

public import Solution.Incoming.JointReaction
public import Solution.Incoming.TrackingAv
public import Solution.Incoming.VelSmooth

@[expose] public section

/-! # Selecting the entrance neighborhood before the levels -/

noncomputable section
open Set
open scoped ContDiff
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model}

def IncomingParams.withRadius (ip : IncomingParams p) {R : ℝ} (hr : 0 < R)
    (hR : R ≤ ip.R_inc) : IncomingParams p :=
  { ip with
    R_inc := R
    hR_inc_pos := hr
    hR_inc_le_V := hR.trans ip.hR_inc_le_V
    hR_inc_le_Z := hR.trans ip.hR_inc_le_Z
    hR_inc_le_A := hR.trans ip.hR_inc_le_A
    hR_val_cover := by
      have := mu_nonneg p 1
      exact (mul_le_mul_of_nonneg_left hR (by positivity)).trans_lt ip.hR_val_cover
    hsafe_ball := fun e he u v hu hv => ip.hsafe_ball e he u v (hu.trans_le hR) (hv.trans_le hR)
    hF_lip := fun n e he u v w z hu hv hw hz => ip.hF_lip n e he u v w z
      (hu.trans_le hR) (hv.trans_le hR) (hw.trans_le hR) (hz.trans_le hR)
    hG_lip := fun n e he u v w z hu hv hw hz => ip.hG_lip n e he u v w z
      (hu.trans_le hR) (hv.trans_le hR) (hw.trans_le hR) (hz.trans_le hR)
    hF_e_lip := fun n e he u v hu hv => ip.hF_e_lip n e he u v (hu.trans_le hR) (hv.trans_le hR)
    hG_e_lip := fun n e he u v hu hv => ip.hG_e_lip n e he u v (hu.trans_le hR) (hv.trans_le hR)
    hQ_F_u_lip := fun n e he u w v hu hw hv => ip.hQ_F_u_lip n e he u w v
      (hu.trans_le hR) (hw.trans_le hR) (hv.trans_le hR)
    hFv_bd := fun n a v ha hv hu => ip.hFv_bd n a v (ha.trans_le hR) (hv.trans_le hR)
      (hu.trans_le hR) }

structure OperatorWindow (ip : IncomingParams p) where
  E : ℝ
  V : ℝ
  hE : 0 < E
  hV : 0 < V
  velocity : ∀ (n : ℕ) {e T t : ℝ} {u₀ v₀ : X} {u v : ℝ → X} {Y : X},
    e ∈ Ioo 0 E → t ∈ Ioc 0 T → 2 ≤ t → e*t ≤ 2*ip.rp.b_max →
    mild p n 1 0 (Icc 0 T) u₀ (fun r => F p n e (u r) (v r)) u →
    mild p n e 0 (Icc 0 T) v₀ (fun r => e • G p n e (u r) (v r)) v →
    (∀ r ∈ Icc 0 T, ‖u r‖ < ip.R_inc ∧ ‖v r‖ < ip.R_inc) →
    proj n Y = Y → lap p (v t) (Y - G p n e (u t) (v t)) →
    ‖Y‖ ≤ V * (1 + (e*t)⁻¹)
  Fbound : ℝ
  Gbound : ℝ
  L : ℝ
  hF : 0 < Fbound
  hG : 0 < Gbound
  hL : 0 < L
  fast : ∀ n, DerivativeBall (jointFast p n) ip.R_inc Fbound
  slow : ∀ n, DerivativeBall (jointSlow p n) ip.R_inc Gbound
  equilibrium : ∀ (n : ℕ) {a b : ℝ} {v w : X},
    let g := buildChart ip.rp.fc n
    let fv := graphFv p ip.rp.fc.fb.hL ip.rp.fc.fb.gp n
    let d := L * (|a-b|+‖v-w‖)
    |a| < ip.R_inc → |b| < ip.R_inc → ‖v‖ < ip.R_inc → ‖w‖ < ip.R_inc →
    ‖g.U a v‖ < ip.R_inc → ‖g.U b w‖ < ip.R_inc →
    speed p n g a v = 0 → speed p n g b w = 0 →
    ‖fderiv ℝ (fun u => F p n 0 u v) (g.U a v)‖ ≤ μ p 1 / 16 ∧
    ‖fderiv ℝ (fun u => F p n 0 u v) (g.U a v) -
      fderiv ℝ (fun u => F p n 0 u w) (g.U b w)‖ ≤ d ∧
    ‖fv a v - fv b w‖ ≤ d ∧
    ‖deriv (fun u => g.U u v) a - deriv (fun u => g.U u w) b‖ ≤ d ∧
    |deriv (fun u => speed p n g u v) a - deriv (fun u => speed p n g u w) b| ≤ d

private theorem operator_window_from (ip : IncomingParams p) (ha : admissible p) :
    ∃ ip : IncomingParams p, Nonempty (OperatorWindow ip) := by
  have hz : ‖(0:X)‖ < ip.R_inc := by rw [norm_zero]; exact ip.hR_inc_pos
  have hs := ip.hsafe_ball 0 ⟨le_rfl,ip.he_safe_pos.le⟩ 0 0 hz hz
  obtain ⟨a,ha',M,hM,hf⟩ := derivative_ball (f := jointFast p 0) (contDiffAt_F ha.1 0 hs)
  obtain ⟨b,hb,N,hN,hg⟩ := derivative_ball (f := jointSlow p 0) (contDiffAt_G ha.1 0 hs)
  obtain ⟨c,hc,hc',L,hL,h⟩ := exists_op_lip_ball ip ha
  obtain ⟨d,hd,_,E,hE,_,V,hV,hv⟩ := norm_V_slow_of_coupled ip ha
  let R := min (min c d) (min a b)
  have hr : 0 < R := lt_min (lt_min hc hd) (lt_min ha' hb)
  have hr' : R ≤ c := (min_le_left _ _).trans (min_le_left _ _)
  have hrd : R ≤ d := (min_le_left _ _).trans (min_le_right _ _)
  let ip' := ip.withRadius hr (hr'.trans hc')
  refine ⟨ip',⟨⟨E,V,hE,hV,?_,M,N,L,hM,hN,hL,?_,?_,?_⟩⟩⟩
  · intro n e T t u₀ v₀ u v Y he ht ht' ht'' hu hw hbd
    exact hv n he ht ht' ht'' hu hw (fun r hr =>
      ⟨(hbd r hr).1.trans_le hrd,(hbd r hr).2.trans_le hrd⟩)
  · intro n
    rw [← jointFast_proj]
    exact (hf.restrict ((min_le_right _ _).trans (min_le_left _ _))).project n
  · intro n
    rw [← jointSlow_proj]
    exact (hg.restrict ((min_le_right _ _).trans (min_le_right _ _))).project n
  intro n u y v w g fv d hu hy hv hw hv' hw' hu₀ hy₀
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h n (hu.trans_le hr') (hy.trans_le hr') (hv.trans_le hr')
    (hw.trans_le hr') (hv'.trans_le hr') (hw'.trans_le hr')
  exact ⟨h₁,h₂,h₃,h₄ hu₀ hy₀⟩

theorem operator_window (ha : admissible p) :
    ∃ ip : IncomingParams p, Nonempty (OperatorWindow ip) :=
  operator_window_from (buildIncomingParams ha) ha

end FoldExit.Incoming
