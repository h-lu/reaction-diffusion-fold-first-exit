module

public import Solution.Smoothing.SourceBounds

@[expose] public section

/-! # Propagation of the initial Sobolev order to the whole stopped interval -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Smoothing
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity MeasureTheory
variable {p : Model} {k i j n N : ℕ} {d s t T C L A K M R e : ℝ}
    {w y : X} {u v f g : ℝ → X}
variable {a : ℝ}
open FoldExit.Inner
variable {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
  {J : LagRates} {q₀ E : ℝ} {x : Input} {r : Run} {z : Contact} {m : Family}

def atInput (p : Model) (k : ℕ) (x : Input) (A : ℝ) :=
  Fields p k (down p x.1) (down p x.2) A

def atTime (p : Model) (k : ℕ) (r : Run) (t C : ℝ) :=
  Fields p k (r.u t) (r.v t) C

lemma step_initial (h : Entry S J q₀ n e x z r) (hR : e ≤ R)
    (hl : Gain L) (hm : 0 < M) (hF : sourceControl ip R k M)
    (hx : atInput p (k+1) x A) (hc : 0 ≤ C) (hh : ∀ t ∈ Icc 0 r.t, atTime p k r t C)
    (ht : t ∈ Icc 0 r.t) :
    atTime p (k+1) r t (A + L*(2*C + 3*(M*(1+C)))) := by
  obtain ⟨hu,hv⟩ := h.stopped.mild le_rfl
  obtain ⟨hf,hg⟩ := continuous_source h
  have hb := fun s (hs : s ∈ Icc 0 r.t) => source_at h hR hF hs (hh s hs)
  have hm' : 0 ≤ M*(1+C) := by positivity
  refine ⟨hl.bounded one_pos ht hm' hu hf ?_ (sob_proj hx.fast n) (fun s hs => (hh s hs).fast),
    hl.bounded h.he.1 ht hm' hv hg ?_ (sob_proj hx.slow n) (fun s hs => (hh s hs).slow)⟩
  · intro s hs
    rw [one_mul]
    exact (hb s hs).fast
  intro s hs
  simpa only [abs_of_pos h.he.1] using sob_smul (hb s hs).slow e

theorem initial_order (H : Region ip R) (hA : 0 ≤ A) (k : ℕ) :
    ∃ C > (0:ℝ), ∀ {n e x z r}, Entry S J q₀ n e x z r → e ≤ R →
      atInput p k x A → ∀ t ∈ Icc 0 r.t, atTime p k r t C := by
  induction k with
  | zero =>
    refine ⟨ip.R_inc,ip.hR_inc_pos,?_⟩
    intro n e x z r h _ _ t ht
    obtain ⟨hu,hv⟩ := h.small_fields t ht
    exact ⟨sob_zero.mpr hu.le,sob_zero.mpr hv.le⟩
  | succ k ih =>
    obtain ⟨C,hc,h⟩ := ih
    obtain ⟨L,hl⟩ := gain_exists
    obtain ⟨M,hm,hF⟩ := H.source k
    have := hl.1
    refine ⟨A + L*(2*C + 3*(M*(1+C))),by positivity,?_⟩
    intro n e x z r H he hx t ht
    exact step_initial H he hl hm hF hx hc.le (h H he (hx.drop (Nat.le_succ k))) ht

def initialBound (p : Model) (B : Box) :=
  max (B.r + |center p B.b|) (B.δ + |B.b|)

lemma at_entrance (hh : 1 ≤ p.h) (hx : x ∈ ball p B) :
    atInput p (p.h-1) x (initialBound p B) := by
  constructor
  · refine (sob_down hh _).mono (le_trans ?_ (le_max_left _ _))
    have h := norm_add_le (x.1 - flat (center p B.b)) (flat (center p B.b))
    rw [sub_add_cancel,Spectral.norm_flat] at h
    exact h.trans (add_le_add_left hx.2.1 _)
  refine (sob_down hh _).mono (le_trans ?_ (le_max_right _ _))
  have h := norm_add_le (x.2 - flat B.b) (flat B.b)
  rw [sub_add_cancel,Spectral.norm_flat] at h
  exact h.trans (add_le_add_left hx.2.2 _)

end FoldExit.Smoothing
