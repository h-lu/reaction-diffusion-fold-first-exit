module

public import Solution.SmoothInput.ProfileLimits

@[expose] public section

/-! # Uniform motion bounds on the final time interval -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.SmoothInput
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Sensitivity FoldExit.Sampling FoldExit.Separation
variable {W : Domain ip B m} {J : Upper.Context h} {lam : Option ℝ} {hl : 0 < p.L}
  {z z' : ℕ → X} {uₙ : ℕ → X} {T M E' σ : ℝ} {R : ℕ → X → ℝ → Exit}
variable {U : Set X} {F : ℕ → X → ℝ → Exit}
variable {A : Airy} {D : ℕ → Input → Exit} {Y : ℝ} {r₁ r₂ : Run}

def drift (r : Run) (s Y : ℝ) :=
  s ≤ r.t ∧ ∀ t ∈ Icc s r.t,
    ‖r.u r.t-r.u t‖ ≤ Y*(r.t-t) ∧ ‖r.v r.t-r.v t‖ ≤ Y*(r.t-t)

lemma uniform_late (h : Setup ip B m E b θ I) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ n, ∀ x ∈ ball p B, θ/ε ≤ (m.run n ε x).t := by
  let L := lagConstants ip h.D h.J h.S.hI.le h.S.hY.le
  let M := max L.M (4*L.K/B.ρ)
  have ht := eta_tendsto.const_mul M
  rw [mul_zero] at ht
  filter_upwards [Ioo_mem_nhdsGT h.H.hE,ht.eventually_le_const
    (show 0 < B.b/4 by linarith only [h.H.hb.1])] with ε he ht' n x hx
  have hu := h.H.entry n x hx ε he
  have hd := hu.separation L (M:=M) le_rfl
  apply (div_le_iff₀' he.1).mpr
  linarith only [h.time.2,ht',hu.red.lo,hd]

lemma terminal_drift (J : Upper.Context h) :
    ∃ Y > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ n, ∀ x ∈ ball p B,
      drift (m.run n ε x) (θ/ε) Y := by
  obtain ⟨M,hM,hb⟩ := Alignment.velocity_regular h
  let Y := max M (J.op.V*(1+θ⁻¹))
  have hy : 0 < Y := hM.trans_le (le_max_left _ _)
  refine ⟨Y,hy,?_⟩
  filter_upwards [uniform_late h,Ioo_mem_nhdsGT h.H.hE,Ioo_mem_nhdsGT J.op.hE,
    Ioo_mem_nhdsGT (half_pos h.width.pos)] with ε hl he hv ha n x hx
  let r := m.run n ε x
  have hu := h.H.entry n x hx ε he
  have hm : ∀ t ∈ Icc (θ/ε) r.t, ∃ q : Transport.Motion p n ε r t Y, ‖q.U‖ ≤ Y := by
    intro t ht
    have ht' : t ∈ Ioc 0 r.t := ⟨(div_pos h.width.pos he.1).trans_le ht.1,ht.2⟩
    have hd := (div_le_iff₀' he.1).mp ht.1
    have h₂ : 2 ≤ t := le_trans ((le_div_iff₀ he.1).mpr (by linarith only [ha.2])) ht.1
    obtain ⟨q⟩ := Transport.entry_motion hu J.op hv.2 ht' h₂ h.width.pos hd (Y:=Y)
      (le_max_right _ _)
    exact ⟨q,(hb n _ hx ε he t (Ioc_subset_Icc_self ht') hd _ q.lapU).norm.trans (le_max_left _ _)⟩
  refine ⟨hl n x hx,fun t ht => ?_⟩
  obtain ⟨hf,hs⟩ := hu.stopped.mild le_rfl
  have hp := (div_pos h.width.pos he.1).le.trans ht.1
  have hs' := Icc_subset_Icc_left hp (b:=r.t)
  constructor
  · refine left_estimate ht.2 hy.le (hf.2.1.mono hs') ?_
    intro s hs
    obtain ⟨q,hq⟩ := hm s ⟨ht.1.trans hs.1.le,hs.2.le⟩
    exact ⟨_,q.fast,hq⟩
  refine left_estimate ht.2 hy.le (hs.2.1.mono hs') ?_
  intro s hs
  obtain ⟨q,_⟩ := hm s ⟨ht.1.trans hs.1.le,hs.2.le⟩
  refine ⟨_,q.slow,?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos he.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (he.2.trans J.unit).le).trans q.bound

end FoldExit.SmoothInput
