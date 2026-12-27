module

public import Solution.Inner.Observation

public section

/-! # Exponential relaxation to the selected transverse value -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t θ M C d K : ℝ} {n : ℕ} {x : Input} {z : Contact} {r : Run} {v w : X}
variable {a b s Y : ℝ} {V : X} {A : OperatorWindow ip} {H : SpatialWindow ip}

lemma Late.normal_test (h : Late S J q₀ n e x z r H A) (ht : nearby e z r t)
    (u : UniformPath ip B.b M) (hs : SurfaceBounds ip.rp.fc K)
    (he : e ≤ d) (hd : lapFactor S J B.ρ M H A * Real.sqrt (η e) ≤ d)
    (hf : ‖(avg (r.u t),r.v t)-(critical (buildChart ip.rp.fc n) z,z.v)‖ ≤ d) :
    let g := buildChart ip.rp.fc n
    let y := normalPath g r e
    let w := stableValue ip.rp.fc n z
    ∃ V, HasDerivWithinAt y V (Iic t) t ∧
      inner ℝ V (y t-w) ≤ -(μ p 1/2)*‖y t-w‖^2 + normalCost A K S.Y M*d*‖y t-w‖ := by
  intro g y w
  obtain ⟨V,q,hv,_⟩ := h.actual ht
  have hf' := Frame.contact h.red
  have hq : CloseFrame ip n z (critical g z) e (r.u t) (r.v t) V S.Y d :=
    ⟨q,hf',he,hf,(h.diffusion ht u q).trans hd⟩
  obtain ⟨W,hw,hl⟩ := h.toEntry.fast_velocity ⟨(h.time ht).2,ht.1⟩
  obtain ⟨ha,D,hD,hL⟩ := normal_equation h.he.1 q.invariant hw hl hv
  obtain ⟨_,h₀,h₁⟩ := h.red.stable_equation
  have h₂ := (h.red.field z.T (right_mem_Icc.mpr h.red.red.1.le)).graph
  exact ⟨D,hD,frozen_test hf' ha h₀ hL h₁
    (hq.normal_error hs A h₂ (u.terminal h.red h.hb.1))⟩

theorem Late.relaxation (h : Late S J q₀ n e x z r H A)
    (u : UniformPath ip B.b M) (hs : SurfaceBounds ip.rp.fc K)
    (hs' : nearby e z r s) (ht : nearby e z r t) (hst : s ≤ t)
    (he : e ≤ d) (hd : lapFactor S J B.ρ M H A * Real.sqrt (η e) ≤ d)
    (hf : ∀ x ∈ Icc s t, ‖(avg (r.u x),r.v x)-(critical (buildChart ip.rp.fc n) z,z.v)‖ ≤ d) :
    let g := buildChart ip.rp.fc n
    ‖normalPath g r e t - stableValue ip.rp.fc n z‖ ≤
      Real.exp (-(μ p 1/2)*(t-s))*(S.Y+stableCost A M) + normalCost A K S.Y M*d/(μ p 1/2) := by
  intro g
  obtain ⟨_,q,_⟩ := h.actual hs'
  have hc := (normal_continuous h.toEntry).mono (Icc_subset_Icc (h.time hs').2.le ht.1)
  have hn := normalCost_nonneg A (zero_le_one.trans hs.one) S.hY.le u.pos.le
  have hw := h.red.stable_bound A (u.terminal h.red h.hb.1)
  have hx := normal_decay (w := stableValue ip.rp.fc n z) ip.rp.fc.fb.hL hst
    (mul_nonneg hn (h.he.1.le.trans he)) hc (fun x hx =>
      h.normal_test (nearby.interval h.he.1 hs' ht (Ioc_subset_Icc_self hx)) u hs he hd
        (hf x (Ioc_subset_Icc_self hx)))
  exact hx.trans (add_le_add (mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add q.bound hw)) (Real.exp_pos _).le) le_rfl)

end FoldExit.Inner
