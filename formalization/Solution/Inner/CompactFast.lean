module

public import Solution.Inner.CompactGraph

@[expose] public section

/-! # Account for the three contributions to the fast error in (2.12) -/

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

def compactFast (Y U P L K C : ℝ) :=
  Y+U*P+L*(C+compactSize K C)^2+compactSize K C*(5/4)

lemma fast_cost (he : 0 < e) (he' : 1 ≤ ell e) (hY : 0 ≤ Y) (hU : 0 ≤ U) (hP : 0 ≤ P)
    (hL : 0 ≤ L) (hb : |b| ≤ η e*(C+compactSize K C)) :
    e*Y+U*(P*η e^2)+L*|b|^2+compactSize K C*η e^2*ell e*(5/4) ≤
      compactFast Y U P L K C*η e^2*ell e := by
  have h₁ : e ≤ η e^2*ell e :=
    ((le_mul_of_one_le_right he.le he').trans (eps_log he)).trans
      (le_mul_of_one_le_right (sq_nonneg _) he')
  have h₂ := le_mul_of_one_le_right (sq_nonneg (η e)) he'
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hb 2) hL
  unfold compactFast
  linarith only [mul_le_mul_of_nonneg_left h₁ hY,mul_le_mul_of_nonneg_left h₂ (mul_nonneg hU hP),
    h₃,mul_le_mul_of_nonneg_left h₂ (mul_nonneg hL (sq_nonneg (C+compactSize K C)))]

lemma Window.fast_result (h : Window S J q₀ n e x z r H A a M)
    (u : SurfaceBounds ip.rp.fc U) (hl : GraphRemainder ip L) (hs : allowed z r e a s)
    (he : 1 ≤ ell e) (hp : 0 ≤ P) (hd : ‖r.v (fastTime z e s)-z.v‖ ≤ P*η e^2)
    (y : ℝ) :
    let g := buildChart ip.rp.fc n
    let t := fastTime z e s
    let v := scaledMean g z r e s
    |v| ≤ C+compactSize K C → |η e*v-η e*y| ≤ compactSize K C*η e^2*ell e →
    ‖r.u t-resting g z-(η e*y) • phi g z‖ ≤ compactFast S.Y U P L K C * η e^2*ell e := by
  intro g t v hx hy
  have hb : avg (r.u t)-critical g z=η e*v := sub_eq_iff_eq_add'.mpr
    (scaled_mean_eq h.he.1).symm
  obtain ⟨h₁,h₂⟩ := h.graph_taylor hl (avg (r.u t))
  rw [hb] at h₁
  have hf := graph_sum (h.fast_graph u hs hd) h₁ hy h₂
  refine hf.trans (fast_cost h.he.1 he S.hY.le (zero_le_one.trans u.one) hp hl.pos.le ?_)
  rw [abs_mul,abs_of_pos (eta_positive h.he.1)]
  exact mul_le_mul_of_nonneg_left hx (eta_positive h.he.1).le

end FoldExit.Inner
