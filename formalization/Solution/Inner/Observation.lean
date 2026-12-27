module

public import Solution.Inner.NormalComparison

@[expose] public section

/-! # Evaluation times on the continued portion of the trajectory -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t θ M C d K : ℝ} {n : ℕ} {x : Input} {z : Contact} {r : Run} {v w : X}
variable {a b s Y : ℝ} {V : X} {A : OperatorWindow ip} {H : SpatialWindow ip}

structure Late (S : StripData ip D B.b) (J : LagRates) (q₀ : ℝ) (n : ℕ) (e : ℝ)
    (x : Input) (z : Contact) (r : Run) (H : SpatialWindow ip) (A : OperatorWindow ip) : Prop
    extends Entry S J q₀ n e x z r where
  chart : chartOK p n (buildChart ip.rp.fc n) B
  velocity : e < A.E
  spatial : e ≤ H.E
  size : e < ip.R_inc
  early : e ≤ B.b/8
  scale : η e ≤ B.b/4
  unit : η e ≤ 1/4
  separate : trackingCut S J B.ρ * η e^2 ≤ η e/2

def nearby (e : ℝ) (z : Contact) (r : Run) (t : ℝ) :=
  t ≤ r.t ∧ |e*t-z.T| ≤ η e*Real.sqrt (η e)

lemma nearby.interval (he : 0 < e) (hs : nearby e z r s) (ht : nearby e z r t)
    {y : ℝ} (hy : y ∈ Icc s t) : nearby e z r y := by
  have h₁ := (abs_le.mp hs.2).1
  have h₂ := (abs_le.mp ht.2).2
  exact ⟨hy.2.trans ht.1,abs_le.mpr
    ⟨h₁.trans (sub_le_sub (mul_le_mul_of_nonneg_left hy.1 he.le) le_rfl),
    (sub_le_sub (mul_le_mul_of_nonneg_left hy.2 he.le) le_rfl).trans h₂⟩⟩

lemma Late.time (h : Late S J q₀ n e x z r H A) (ht : nearby e z r t) :
    B.b/4 ≤ e*t ∧ 0 < t := by
  have hp : 0 < η e := Real.rpow_pos_of_pos h.he.1 _
  have h₁ := ht.2.trans (mul_le_of_le_one_right hp.le
    (Real.sqrt_le_one.mpr (by linarith only [h.unit])))
  have h₂ : B.b/4 ≤ e*t := by linarith only [h.scale,h.red.lo,(abs_le.mp h₁).1,h.hb.1]
  exact ⟨h₂,pos_of_mul_pos_right ((by linarith only [h.hb.1] : 0 < B.b/4).trans_le h₂) h.he.1.le⟩

lemma Late.actual (h : Late S J q₀ n e x z r H A) (ht : nearby e z r t) :
    ∃ V, Actual ip n e (r.u t) (r.v t) V S.Y ∧
      HasDerivWithinAt r.v (e • V) (Iic t) t ∧ ‖V‖ ≤ actualRate A B.b := by
  have ht' := (h.time ht).1
  obtain ⟨_,V,hd,_,hl,hv⟩ := actual_velocity h.toEntry A h.velocity h.early ht' ht.1
  exact ⟨V,actual_point h.toEntry h.size ht.1 ht' hl,hd,hv⟩

lemma Late.diffusion (h : Late S J q₀ n e x z r H A) (ht : nearby e z r t)
    (u : UniformPath ip B.b M) (q : Actual ip n e (r.u t) (r.v t) V S.Y) :
    let g := buildChart ip.rp.fc n
    ‖V-G p n e (r.u t) (r.v t) - (z.V - slow p n g z.v)‖ ≤
      lapFactor S J B.ρ M H A * Real.sqrt (η e) := by
  have he : e*t/e = t := mul_div_cancel_left₀ _ h.he.1.ne'
  exact contact_laplacian (θ := e*t) h.toEntry H A u h.chart h.velocity h.spatial h.early
    (by rw [he]; exact ht.1) h.unit h.scale h.separate ht.2 (by rw [he]; exact q.laplace)

end FoldExit.Inner
