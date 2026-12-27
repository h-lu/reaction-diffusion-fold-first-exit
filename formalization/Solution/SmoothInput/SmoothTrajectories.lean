module

public import Solution.SmoothInput.PolynomialOffset

@[expose] public section

/-! # Persistence of arbitrary fixed Sobolev orders for a smooth input -/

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
variable {H₀ : ℕ} {P : ℝ → Exit}
open FoldExit.Tails
variable {Z : Contact} {n₀ : ℕ}

def regularData (p : Model) (x : Input) := smooth p (down p x.1) ∧ smooth p (down p x.2)

lemma regular_pair (hh : 1 ≤ p.h) (hv : smooth p v) (a : ℝ) : regularData p (flat a,v) := by
  refine ⟨?_,smooth_down hh hv⟩
  change smooth p (down p (flat a))
  rw [down_flat hh]
  exact fun k => (sob_flat p k a).summable

lemma smooth_order (hv : smooth p v) (k : ℕ) :
    Sob p k v (normS p ((k:ℝ)+1) v) := by
  rw [sob_iff,add_sub_cancel_right]
  simp only [Real.rpow_natCast]
  exact ⟨hv k,le_rfl⟩

lemma smooth_trajectories (h : Setup ip B m E b θ I)
    (hx : x ∈ ball p B) (hu : regularData p x) (k : ℕ) :
    ∃ C > (0:ℝ), ∀ n, ∀ ε ∈ Ioo 0 E, let r := m.run n ε x
      ∀ t ∈ Icc 0 r.t, FourBounds p n k r ε t C := by
  have hf := smooth_order hu.1 k
  have hg := smooth_order hu.2 k
  have hi : atInput p k x (max (normS p ((k:ℝ)+1) (down p x.1)) (normS p ((k:ℝ)+1) (down p x.2))) :=
    ⟨hf.mono (le_max_left _ _),hg.mono (le_max_right _ _)⟩
  obtain ⟨C,hc,hb⟩ := initial_order (S:=h.S) (J:=h.J) (q₀:=h.q₀)
    h.W.region hi.fast.nn k
  obtain ⟨M,hm,hF⟩ := h.W.region.source k
  refine ⟨max C (M*(1+C)),hc.trans_le (le_max_left _ _),?_⟩
  intro n ε he r t ht
  have hy := h.H.entry n x hx ε he
  have he' := he.2.le.trans h.heR
  have hf' := hb hy he' hi t ht
  simpa only [mul_one] using extend_fields hy he' hm hF (C:=C) (A:=1)
    (by simpa only [mul_one] using hf') le_rfl ht

lemma four_high (hu : FourBounds p n (k+2*l) r₁ ε s C) (N : ℕ) :
    FourTails p N n k r₁ ε s (C/q p N^l) :=
  ⟨gain_tail hu.fields.fast N,gain_tail hu.fields.slow N,
    gain_tail hu.sources.fast N,gain_tail hu.sources.slow N⟩

lemma all_orders (h : Setup ip B m E b θ I)
    (hx : x ∈ ball p B) (hu : regularData p x) (k l : ℕ) :
    ∃ C > (0:ℝ), ∀ n, ∀ ε ∈ Ioo 0 E, let r := m.run n ε x
      ∀ t ∈ Icc 0 r.t, ∀ N, FourTails p N n k r ε t (C/q p N^l) := by
  obtain ⟨C,hc,hb⟩ := smooth_trajectories h hx hu (k+2*l)
  exact ⟨C,hc,fun n ε he t ht N => four_high (hb n ε he t ht) N⟩

end FoldExit.SmoothInput
