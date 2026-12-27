module

public import Solution.Stationary.MovingColumns

@[expose] public section

/-! # Pointwise convergence and domination of the effective source -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.Stationary

set_option autoImplicit false
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry FoldExit.Incoming
open FoldExit.Observation FoldExit.Estimate FoldExit.Regularity FoldExit.Smoothing
open FoldExit.ReducedError FoldExit.Tails FoldExit.LocalFlow FoldExit.Leakage FoldExit.Sensitivity FoldExit.Kernel
open FoldExit.Coupling FoldExit.Background FoldExit.Principal FoldExit.Detection

variable {p : Model} {B D : Box} {m : Family} {x y : Input} {k n j d i : ℕ}
  {a t s c C K E b θ ε L A M T γ σ δ τ α : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {W : Sensitivity.Domain ip B m} {hl : 0 < p.L}
  {u v w z : X} {ys : ℕ → Input} {ts ss : ℕ → ℝ}
  {φ ψ : Reaction} {lam : Option ℝ} {fast : Bool} {Z Y : X →L[ℝ] X}


def integrand (hl : 0 < p.L) (m : Family) (lam : Option ℝ)
    (Z Y : X →L[ℝ] X) (φ ψ : Reaction) (x : Input) :=
  limitValue p (potential hl m x lam) (observer hl m x lam)
    (target p m x lam Z φ) (target p m x lam Y ψ)

lemma Tracks.target_limit (H : Tracks p m lam ys ss x s)
    (h : Setup ip B m E b θ I) (hx : x ∈ ball p B)
    (ha : FoldExit.allowed lam) (hs : 0 < s)
    (hy : Tendsto ys atTop (𝓝 x)) (hr : Tendsto ss atTop (𝓝 s))
    (L : X →L[ℝ] X) (hf : regularOn φ h.R) :
    Tendsto (fun i => target p m (ys i) lam L φ (ss i)) atTop (𝓝 (target p m x lam L φ s)) := by
  have hu := H.react_limit h hx ha hs hy hf tendsto_id (tendsto_const_nhds (x:=0))
  have ht := (L.continuous.tendsto _).comp hu
  have he := (hr.const_mul (-2)).rexp
  unfold target pulseProfile limitField
  exact he.smul ht

lemma Tracks.converges (H : Tracks p m lam ys ss x s)
    (h : Setup ip B m E b θ I) (hx : x ∈ ball p B) (ht : tiny p B.b b x)
    (ha : FoldExit.allowed lam) (hs : 0 < s)
    (hy : Tendsto ys atTop (𝓝 x)) (hr : Tendsto ss atTop (𝓝 s))
    (hb : ∀ᶠ i in atTop, ys i ∈ ball p B ∧ tiny p B.b b (ys i))
    (Z Y : X →L[ℝ] X) (hf : regularOn φ h.R) (hg : regularOn ψ h.R) :
    Tendsto (fun i => integrand ip.rp.fc.fb.hL m lam Z Y φ ψ (ys i) (ss i)) atTop
      (𝓝 (integrand ip.rp.fc.fb.hL m lam Z Y φ ψ x s)) := by
  obtain ⟨K,hK⟩ := observe_bound h
  obtain ⟨hc,hd⟩ := H.columns_limit h hx ha hs hy
  have hu (L : X →L[ℝ] X) {f : Reaction} (hf : regularOn f h.R) :
      Tendsto (fun i => target p m (ys i) lam L f (ss i)) atTop (𝓝 (target p m x lam L f s)) :=
    H.target_limit h hx ha hs hy hr L hf
  have hm := hb.and (hr.eventually (lt_mem_nhds hs))
  have h₁ : ∀ᶠ i in atTop, Kernel.Stable (dissipation p B.b)
      (potential ip.rp.fc.fb.hL m (ys i) lam (ss i)) :=
    hm.mono fun _ hi => stable h hi.1.1 hi.1.2 ha hi.2
  have h₂ : ∀ᶠ i in atTop, Observer K (observer ip.rp.fc.fb.hL m (ys i) lam (ss i)) :=
    hm.mono fun _ hi => hK hi.1.1 ha hi.2
  have hm' := future_limit (stable h hx ht ha hs) h₁ hc h₂ hd (hu Z hf) p
  unfold integrand limitValue
  exact (hu Y hg).add hm'

lemma integrand_cont (h : Setup ip B m E b θ I) (hx : x ∈ ball p B) (ht : tiny p B.b b x)
    (ha : FoldExit.allowed lam) (Z Y : X →L[ℝ] X)
    (hf : regularOn φ h.R) (hg : regularOn ψ h.R) :
    ContinuousOn (integrand ip.rp.fc.fb.hL m lam Z Y φ ψ x) (Ioi 0) := by
  intro s hs
  apply ContinuousAt.continuousWithinAt
  apply tendsto_iff_seq_tendsto.mpr
  intro ss hr
  exact (tracks_time h hx ha hs hr).converges h hx ht ha hs tendsto_const_nhds hr
    (Eventually.of_forall fun _ => ⟨hx,ht⟩) Z Y hf hg

lemma future_bound {P R : ℝ → X →L[ℝ] X} (hp : Kernel.Stable γ P)
    (hr : Observer K R) (p : Model) (w : X) :
    ‖future p P R w‖ ≤ (2/γ*K)*‖w‖ := by
  have hd := neg_neg_of_pos (half_pos hp.pos)
  refine (norm_integral_le_of_norm_le ((integrableOn_exp_mul_Ioi hd 0).mul_const (K*‖w‖))
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht => observed_decay hp hr p ht.le le_rfl)).trans_eq ?_
  rw [integral_mul_const,integral_exp_mul_Ioi hd,mul_zero,Real.exp_zero]
  ring

lemma integrand_bound (h : Setup ip B m E b θ I) (ha : FoldExit.allowed lam)
    (Z Y : X →L[ℝ] X) (hf : regularOn φ h.R) (hg : regularOn ψ h.R) :
    ∃ C, ∀ {x s}, x ∈ ball p B → tiny p B.b b x → 0 < s →
      ‖integrand ip.rp.fc.fb.hL m lam Z Y φ ψ x s‖ ≤ Real.exp (-2*s)*C := by
  obtain ⟨K,hK⟩ := observe_bound h
  obtain ⟨M,_,hm⟩ := composition_bound h.W.region hf
  obtain ⟨L,_,hl⟩ := composition_bound h.W.region hg
  refine ⟨‖Y‖*L + 2/dissipation p B.b*K*(‖Z‖*M),?_⟩
  intro x s hx ht hs
  have hr := (data h hx).range h.W.region ha hs.le 0
  have hb {φ : Reaction} {C : ℝ} (Z : X →L[ℝ] X) (hc : ‖limitField p φ m x lam s‖ ≤ C) :
      ‖target p m x lam Z φ s‖ ≤ Real.exp (-2*s)*(‖Z‖*C) := by
    rw [target,pulseProfile,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left ((Z.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hc (norm_nonneg _))) (Real.exp_pos _).le
  have ho := hK hx ha hs
  have hp := stable h hx ht ha hs
  have hn := ho.nonneg
  have hd := hp.pos
  refine (norm_add_le _ _).trans ((add_le_add (hb Y (hl hr))
    ((future_bound hp ho p _).trans
      (mul_le_mul_of_nonneg_left (hb Z (hm hr)) (by positivity)))).trans_eq ?_)
  ring

end FoldExit.Stationary
