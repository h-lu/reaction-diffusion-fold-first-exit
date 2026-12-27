module

public import Solution.ReducedError.StaticContraction

@[expose] public section

/-! # A height residual in the opposite projection at the same mean -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.ReducedError
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity MeasureTheory
variable {p : Model} {k i j n N : ℕ} {d s t T C L A K M R e : ℝ}
    {w y : X} {u v f g : ℝ → X}
variable {a : ℝ}
open FoldExit.Inner hiding amplitude
variable {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
  {J : LagRates} {q₀ E : ℝ} {x : Input} {r : Run} {z : Contact} {m : Family}
open FoldExit.Smoothing
variable {l : ℕ} {b β θ : ℝ}
variable {φ : Reaction} {w' y' : X} {e' : ℝ}
variable {U : Set Input} {δ : ℝ}
open FoldExit.Tails
variable {γ α c d₀ : ℝ} {r' : Run}
open FoldExit.LocalFlow
variable {v₀ u₀ z₀ w₀ : X}
open FoldExit.Dual
variable {F G H U₁ V₁ F₁ G₁ : ℝ → ℝ} {σ τ η₀ : ℝ}
open FoldExit.Convolution
variable {P : ℝ × ℝ → Prop} {B₁ B₂ A₁ A₂ : ℝ}
variable {i₁ i₂ : Kind}
variable {I : Branch}
open FoldExit.Leakage
open FoldExit.Recovery
variable {z' : Contact} {g₀ : Chart}
variable {gp : GraphParams p} {fc : FoldChartParams p} {n' : ℕ} {a' : ℝ}

def static (fc : FoldChartParams p) (n : ℕ) (a : ℝ) (y : X) :=
  flat a + statFluct p fc.fb.hL fc.fb.gp n a y

def residual (fc : FoldChartParams p) (n : ℕ) (a : ℝ) (y : X) :=
  statRes p fc.fb.hL fc.fb.gp n a y

lemma split_avg (y : X) : flat (avg y) + Q y = y := by unfold Q; abel

lemma static_bound (ha : |a| < fc.A_c) (hv : ‖y‖ < fc.V_c) (hq : ‖Q y‖ < fc.Z_c)
    (n : ℕ) : ‖static fc n a y‖ < fc.fb.gp.R_g := by
  have hy := (Observation.mean_le y).trans_lt hv
  have hb := fc.fb.hstat_norm n a (avg y) (Q y)
    (by linarith only [ha,fc.hA_eq,fc.hA_pos])
    (by linarith only [hy,fc.hV_eq,fc.hV_pos]) (hq.trans_le fc.hZ_le_Z0) (avg_Q _)
  rwa [split_avg] at hb

lemma static_fixed (ha : |a| < fc.A_c) (hv : ‖y‖ < fc.V_c) (hq : ‖Q y‖ < fc.Z_c)
    (n : ℕ) :
    static fc n a y = flat a + invLapQ p fc.fb.hL (FoldExit.F p n 0 (static fc n a y) y) := by
  have hR : ‖y‖ < fc.fb.gp.R_g :=
    (show ‖y‖ < fc.fb.V₀ by linarith only [hv,fc.hV_eq,fc.hV_pos]).trans_le
      (fc.fb.hV₀_le.trans fc.fb.gp.hV_le_R)
  have h := statFluct_eq fc.fb.hL fc.fb.gp n a hR
  have hb := static_bound ha hv hq n
  unfold static at hb
  rw [fc.fb.gp.hcut_eq n _ _ hb.le hR,invLapQ_Q,map_add] at h
  exact congrArg (flat a + ·) (h.trans (by abel))

lemma Equilibrium.error (h : Equilibrium ip n a w y)
    (hd : ‖FoldExit.F p n 0 w y - FoldExit.F p n' 0 w y‖ ≤ δ) :
    |residual ip.rp.fc n' a y| ≤ 2*δ := by
  let fc := ip.rp.fc
  let U := static fc n' a y
  have hU : ‖U‖ < fc.fb.gp.R_g := static_bound h.coord h.inside.2.1 h.inside.2.2 n'
  have hw := (h.fast.trans_le (inc_g ip)).le
  have hv := h.slow.trans_le (inc_g ip)
  have he := fixed_gap fc.fb.hL fc.fb.gp hw hU.le hv h.fixed
    (static_fixed h.coord h.inside.2.1 h.inside.2.2 n') hd
  rw [sub_self,abs_zero,zero_add] at he
  have hμ := mu_pos fc.fb.hL one_pos
  have hy := (fixed_lip fc.fb.hL fc.fb.gp n' hw hU.le hv).trans
    (mul_le_mul_of_nonneg_left he (by positivity))
  have hx : μ p 1/4 * (2*((μ p 1)⁻¹*δ)) = δ/2 := by field_simp; ring
  rw [hx] at hy
  have hr := Observation.mean_le (FoldExit.F p n 0 w y - FoldExit.F p n' 0 U y)
  rw [show ∀ u v : X, avg (u-v) = avg u - avg v from fun _ _ => rfl,h.zero,zero_sub,abs_neg] at hr
  refine hr.trans ((norm_sub_le_norm_sub_add_norm_sub _ (FoldExit.F p n' 0 w y) _).trans
    ((add_le_add hd hy).trans ?_))
  linarith only [(norm_nonneg _).trans hd]

lemma Equilibrium.compare (h : Equilibrium ip n a w y) (h' : Equilibrium ip n' a' w' y')
    (hd : ‖FoldExit.F p n 0 w y - FoldExit.F p n' 0 w y‖ ≤ δ) :
    ‖w-w'‖ ≤ 2*(|a-a'|+(μ p 1)⁻¹*(δ+ip.L_F_e*‖y-y'‖)) := by
  have hv := ip.hF_lip n' 0 ⟨le_rfl,ip.he_safe_pos.le⟩ w y w y'
    h.fast h.slow h.fast h'.slow
  rw [sub_self,norm_zero,max_eq_right (norm_nonneg _)] at hv
  exact fixed_gap ip.rp.fc.fb.hL _ (h.fast.trans_le (inc_g ip)).le
    (h'.fast.trans_le (inc_g ip)).le (h'.slow.trans_le (inc_g ip)) h.fixed h'.fixed
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hd hv))

end FoldExit.ReducedError
