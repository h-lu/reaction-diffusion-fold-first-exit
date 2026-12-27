module

public import Solution.Wide.JointLaw

public section

/-! # Positive slow time regularity via a common Galerkin trajectory -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Probe
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
open FoldExit.Tails FoldExit.LocalFlow FoldExit.Dual FoldExit.Recovery
open FoldExit.Transport MeasureTheory
variable {p : Model} {B : Box} {m : Family} {x y : Input}
  {i j k n : ℕ} {a t s c C K E b θ ε L A M T D γ σ δ Y R : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {J : Upper.Context h} {r q : Run}
  {u v w z u₀ v₀ u' v' : X} {U V f : ℝ → X}
open FoldExit.CoeffError FoldExit.SmoothGraph
open FoldExit.Span FoldExit.Shift FoldExit.Match FoldExit.Sensitivity FoldExit.Relaxation
variable {W : Sensitivity.Domain ip B m} {H : ℕ} {N φ ψ : ℕ → ℕ} {ys : ℕ → Input} {e g ξ μ₀ : ℕ → ℝ}
variable {lam : Option ℝ} {hl : 0 < p.L} {F₀ : ℕ → Input → Exit} {τ E' : ℝ} {A₀ : Airy} {a₀ b₀ : Exit}
open FoldExit.Separation FoldExit.Injection FoldExit.Leakage
variable {fast : Bool} {d l : ℕ} {α : ℝ} {D₁ : Box} {R₁ : Linearized W (down p x.2)}

lemma shorter (h : Setup ip B m E b θ I) (hs : s ∈ Ioc 0 θ) :
    Width (dissipation p B.b) h.L h.d₀ s := by
  have hl := h.W.bound.pos
  have hc := Convolution.coupling_ge h.W.slope hl.le
  exact ⟨hs.1,hs.2.trans h.width.one,hs.2.trans h.width.window,
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs.2 hl.le)
      (by linarith only [hc])).trans h.width.absorb⟩

lemma distance_pair {q' r' : Run} (h₁ : atDistance p k r r' t C)
    (h₂ : atDistance p k q q' t C) (he : r.u t = q.u t ∧ r.v t = q.v t) :
    atDistance p k r' q' t (C+C) := by
  have hu := sob_sub h₂.fast h₁.fast
  have hv := sob_sub h₂.slow h₁.slow
  rw [he.1,sub_sub_sub_cancel_right] at hu
  rw [he.2,sub_sub_sub_cancel_right] at hv
  exact ⟨hu,hv⟩

lemma rank_gap (h : Setup ip B m E b θ I) (hi : I.idx = some d) (hs : s ∈ Ioc 0 θ)
    (k : ℕ) : ∃ A > (0:ℝ), ∀ {n x y ε T}, Large p n → Motion h x y ε T →
      data p n y = data p n x → atDistance p k (m.run 0 ε x) (m.run 0 ε y)
        (s/ε) (A*resolution p n d ε) := by
  obtain ⟨C,hC,hb⟩ := bounded_clocks h.H h.smooth 2
  obtain ⟨M,hM,hm⟩ := positive_restart h.W h.H h.hh h.heR h.smooth (shorter h hs) k (p.h+d+1)
  refine ⟨2*M*(C+1),by positivity,?_⟩
  intro n x y ε T hn P hd
  have ht := hb n (by have := hn.two; omega)
  obtain ⟨htx,hx⟩ := hm hn hC.le ht x ⟨mem_univ _,P.base⟩
    (tiny_mono P.localBase h.shrink) ε P.param P.small P.unit
  obtain ⟨hty,hy⟩ := hm hn hC.le ht y ⟨mem_univ _,P.perturbed⟩
    (tiny_mono P.localPerturbed h.shrink) ε P.param P.small P.unit
  have rx := (h.H.entry n x P.base ε P.param).stopped
  have ry := (h.H.entry n y P.perturbed ε P.param).stopped
  obtain ⟨Tx,tx,sx,ux,vx⟩ := rx.extend
  obtain ⟨Ty,ty,sy,uy,vy⟩ := ry.extend
  obtain ⟨hu,hv⟩ := Prod.mk.inj hd
  rw [hu] at uy
  rw [hv] at vy
  have he := run_unique_common_T ip.rp.fc.fb.hL P.param.1 (rx.pos.trans tx).le
    (ry.pos.trans ty).le sx sy ux vx uy vy (s/ε)
    ⟨div_nonneg hs.1.le P.param.1.le,le_min ((htx.trans (min_le_left _ _)).trans tx.le)
      ((hty.trans (min_le_left _ _)).trans ty.le)⟩
  refine (distance_pair hx hy he).mono ?_
  rw [← two_mul,← mul_assoc,mul_assoc (2*M),amplitude,entryRate_eq hi]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [add_mul,one_mul]
  exact add_le_add le_rfl (resolution_ge p n d P.param.1.le)

end FoldExit.Probe
