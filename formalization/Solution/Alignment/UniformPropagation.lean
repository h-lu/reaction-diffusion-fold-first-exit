module

public import Solution.Alignment.WidePropagation

public section

/-! # A single estimate for all relative sizes of parameter and projection error -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Alignment
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.Recovery FoldExit.ReducedError FoldExit.CoeffError
variable {p : Model} {ip : IncomingParams p} {fc : FoldChartParams p} {gp : GraphParams p}
  {k i j n N l : ℕ} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E θ t s T e σ L D₀ : ℝ} {x : Input} {w y v u : X} {z z' : Contact}
  {r r' : Run} {h : Setup ip B m E b θ I} {H : OperatorWindow ip}
variable {Y : ℝ} {u' v' V W : X}
variable {D : LagBall ip} {S : StripData ip D B.b} {J : LagRates} {q₀ : ℝ}
variable {P : Transport.Paths h l e σ}
open FoldExit.Transport FoldExit.AiryPole FoldExit.AiryAsymp
variable {G₀ : SpatialWindow ip} {a U D₁ δ ξ τ : ℝ} {q : ScalarData} {g : Chart}
open FoldExit.Crossing
variable {u₀ v₀ f g₀ Z : X} {N₀ R₀ : ℝ}
variable {o : ℝ → ℝ} {s' t' : ℝ} {m₀ : ℕ}
variable {w₀ F₀ F₁ G₁ G₂ U₁ U₂ V₁ V₂ : X}
variable {γ A₀ : ℝ} {u₁ v₁ : ℝ → X} {z₀ : ℝ → ℝ}

lemma large_history (P : Paths h l e σ) (hξ : 0 < ξ) (hc : ξ*η e^2 ≤ σ)
    (hA : 2*ip.R_inc/ξ ≤ A) : history P P.stop (A*(σ/e)) := by
  have he := (eta_cube P.param.1).symm.le.trans
    (pow_le_pow_of_le_one (eta_positive P.param.1).le (eta_unit P) (by decide : 2 ≤ 3))
  have hσ := (le_div_iff₀ P.param.1).mpr
    ((mul_le_mul_of_nonneg_left he hξ.le).trans hc)
  have hp := ip.hR_inc_pos
  have hd := (div_le_iff₀ hξ).mp hA
  have hA' : 0 ≤ A := le_trans (by positivity) hA
  exact fun t ht => (bounded_history P t ht).mono
    (hd.trans (mul_le_mul_of_nonneg_left hσ hA'))

theorem propagation (h : Setup ip B m E b θ I) (Q : PassageBox ip B m E)
    (G₀ : SpatialWindow ip) (H : OperatorWindow ip) (l : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ {σ} (P : Paths h l e σ),
      size (actual P.n m e P.x-actual 0 m e P.x) ≤ C*σ ∧
      history P P.stop (C*min 1 (σ/e)) := by
  obtain ⟨ξ,hξ,K,hk,hs⟩ := small_propagation h Q G₀ H l
  obtain ⟨L,_,hw⟩ := wide_propagation h Q G₀ H l hξ.1
  let C := max (max K L) (max (2*ip.R_inc) (2*ip.R_inc/ξ))
  have hc : K ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hl : L ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have ht : 2*ip.R_inc ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hr : 2*ip.R_inc/ξ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,hk.trans_le hc,?_⟩
  filter_upwards [hs,hw] with e hs' hw' σ P
  suffices size (actual P.n m e P.x-actual 0 m e P.x) ≤ C*σ ∧
      history P P.stop (C*(σ/e)) by
    refine ⟨this.1,?_⟩
    rcases le_total 1 (σ/e) with h₁|h₁
    · rw [min_eq_left h₁,mul_one]
      exact fun t h' => (bounded_history P t h').mono ht
    rw [min_eq_right h₁]
    exact this.2
  rcases le_total σ (ξ*η e^2) with h₁|h₁
  · obtain ⟨ha,hb⟩ := hs' P h₁
    exact ⟨ha.trans (mul_le_mul_of_nonneg_right hc P.pos.le),fun t h' =>
      (hb t h').mono (mul_le_mul_of_nonneg_right hc (div_pos P.pos P.param.1).le)⟩
  exact ⟨(hw' P h₁).trans (mul_le_mul_of_nonneg_right hl P.pos.le),large_history P hξ.1 h₁ hr⟩

end FoldExit.Alignment
