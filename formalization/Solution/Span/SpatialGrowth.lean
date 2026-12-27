module

public import Solution.Span.SlabData

@[expose] public section

/-! # Uniform control of higher norms by the maximum full-field displacement -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Span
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
  {u v w z u₀ v₀ u' v' : X} {U V f g : ℝ → X}

lemma field_pair (h : Setup ip B m E b θ I) (ha : a ∈ Ioc (0:ℝ) 1) (j : ℕ) :
    ∃ L > (0:ℝ), ∀ {r q ε t s C}, Visit h a ε r t → Visit h a ε q s →
      Fields p j (q.u s-r.u t) (q.v s-r.v t) C →
      Fields p j (F p 0 ε (q.u s) (q.v s)-F p 0 ε (r.u t) (r.v t))
        (G p 0 ε (q.u s) (q.v s)-G p 0 ε (r.u t) (r.v t)) (L*C) := by
  obtain ⟨A,hA,hb⟩ := positive_fields h.smooth ha j
  have hl := ip.rp.fc.fb.hL
  have hr := h.W.region
  obtain ⟨l₁,h₁,hf⟩ := field_lip hl hr.fast ip.hR_inc_pos.le hr.cover j hA.le
  obtain ⟨l₂,h₂,hg⟩ := field_lip hl hr.slow ip.hR_inc_pos.le hr.cover j hA.le
  refine ⟨max l₁ l₂,h₁.trans_le (le_max_left _ _),?_⟩
  intro r q ε t s C P H hd
  obtain ⟨x,hx,rfl⟩ := P.data
  obtain ⟨y,hy,rfl⟩ := H.data
  have hu := actual_range h.H hr h.heR hx P.param P.clock
  have hv := actual_range h.H hr h.heR hy H.param H.clock
  have h₃ := hb 0 x hx ε P.param t P.clock P.late
  have h₄ := hb 0 y hy ε H.param s H.clock H.late
  have hc := hd.fast.nn
  have h₅ := (hf hu hv h₃ h₄ hd).mono (mul_le_mul_of_nonneg_right (le_max_left l₁ l₂) hc)
  have h₆ := sob_Q ((hg hu hv h₃ h₄ hd).mono (mul_le_mul_of_nonneg_right (le_max_right l₁ l₂) hc))
  rw [← QCLM_eq_Q,map_sub,QCLM_eq_Q,QCLM_eq_Q] at h₆
  simp only [F,G,proj_zero,add_sub_add_left_eq_sub]
  exact ⟨h₅,h₆⟩

def historyX (r q : Run) (δ s T A : ℝ) :=
  ∀ t ∈ Icc s T, ‖ux r q δ t‖ ≤ A ∧ ‖vx r q δ t‖ ≤ A

theorem spatial_growth (h : Setup ip B m E b θ I) (ha : a ∈ Ioc (0:ℝ) 1) (j : ℕ) :
    ∃ K > (0:ℝ), ∀ {r q ε δ s T A}, Slab h a ε r q δ s T →
      Fields p j (ux r q δ s) (vx r q δ s) A → historyX r q δ s T A →
      ∀ t ∈ Icc s T, Fields p j (ux r q δ t) (vx r q δ t) (K*A) := by
  induction j with
  | zero =>
    refine ⟨1,one_pos,?_⟩
    intro r q ε δ s T A _ _ hX t ht
    rw [one_mul]
    exact ⟨sob_zero.mpr (hX _ ht).1,sob_zero.mpr (hX _ ht).2⟩
  | succ j ih =>
    obtain ⟨M,hM,hb⟩ := ih
    obtain ⟨B₀,hB⟩ := gain_exists
    obtain ⟨L,hL,hf⟩ := field_pair h ha j
    have := hB.1
    refine ⟨1+B₀*(2*M+3*(L*M)),by positivity,?_⟩
    intro r q ε δ s T A P hd hX t ht
    have h₀ := hb P (hd.drop (Nat.le_succ _)) hX
    have h₁ (u : ℝ) (hu : u ∈ Icc s T) :
        Fields p j (fx p ε r q δ u) (gx p ε r q δ u) (L*(M*A)) :=
      hf (P.first _ hu) (P.second _ hu) (h₀ _ hu)
    have hA := hd.fast.nn
    have he := P.eps
    have hn : 0 ≤ L*(M*A) := by positivity
    obtain ⟨hu,hv,hf,hg⟩ := P.mild
    rw [show (1+B₀*(2*M+3*(L*M)))*A = A+B₀*(2*(M*A)+3*(L*(M*A))) by ring]
    exact ⟨bounded_gain hB one_pos ht hn hu hf
      (fun _ hu => by rw [one_mul]; exact (h₁ _ hu).fast) hd.fast (fun _ ht => (h₀ _ ht).fast),
      bounded_gain hB he ht hn hv hg (fun _ ht => by
        simpa only [abs_of_pos he] using sob_smul (h₁ _ ht).slow ε)
        hd.slow (fun _ ht => (h₀ _ ht).slow)⟩

end FoldExit.Span
