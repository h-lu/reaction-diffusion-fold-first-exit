module

public import Solution.Smoothing.EntranceOrder

public section

/-! # Parabolic smoothing at arbitrary positive slow time -/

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

lemma source_factor (hm : 0 < M) (ha : a ∈ Ioc (0:ℝ) 1) (C : ℝ) (j : ℕ) :
    M*(1+C*factor a^j) ≤ M*(1+C)*factor a^j := by
  rw [mul_assoc M (1+C),add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add_left (one_le_pow₀ (factor_one ha)) _) hm.le

lemma step_interior (h : Entry S J q₀ n e x z r) (he : e ≤ 1) (hR : e ≤ R)
    (hl : Gain L) (hm : 0 < M) (hF : sourceControl ip R k M)
    (ha : a ∈ Ioc (0:ℝ) 1) (hc : 0 ≤ C)
    (hh : ∀ t ∈ Icc 0 r.t, a/2 ≤ e*t → atTime p k r t (C*factor (a/2)^j))
    (ht : t ∈ Icc 0 r.t) (hat : a ≤ e*t) :
    atTime p (k+1) r t (stepBound L C (M*(1+C)) j * factor a^(j+1)) := by
  obtain ⟨hu,hv⟩ := h.stopped.mild le_rfl
  obtain ⟨hf,hg⟩ := continuous_source h
  have ha' : a/2 ∈ Ioc (0:ℝ) 1 := ⟨half_pos ha.1,(half_le_self ha.1.le).trans ha.2⟩
  have hb := fun s (hs : s ∈ Icc 0 r.t) (ha : a/2 ≤ e*s) =>
    (source_at h hR hF hs (hh s hs ha)).mono (source_factor hm ha' C j)
  have hm' : 0 ≤ M*(1+C) := by positivity
  refine ⟨hl.interior h.he.1 he ht ha hat hm' hu hf ?_ (fun s hs hu => (hh s hs hu).fast) hc,
    hl.interior h.he.1 le_rfl ht ha hat hm' hv hg ?_ (fun s hs hu => (hh s hs hu).slow) hc⟩
  · intro s hs hi
    rw [one_mul]
    exact (hb s hs hi).fast
  intro s hs hi
  simpa only [abs_of_pos h.he.1] using sob_smul (hb s hs hi).slow e

theorem interior_order (H : Region ip R) (hA : 0 ≤ A) (k j : ℕ) :
    ∃ C > (0:ℝ), ∀ {n e x z r}, Entry S J q₀ n e x z r → e ≤ 1 → e ≤ R →
      atInput p k x A → ∀ a ∈ Ioc (0:ℝ) 1, ∀ t ∈ Icc 0 r.t, a ≤ e*t →
      atTime p (k+j) r t (C*factor a^j) := by
  induction j with
  | zero =>
    obtain ⟨C,hc,h⟩ := initial_order (S:=S) (J:=J) (q₀:=q₀) H hA k
    refine ⟨C,hc,?_⟩
    intro n e x z r H _ hR hx a _ t ht _
    rw [pow_zero,mul_one]
    exact h H hR hx t ht
  | succ j ih =>
    obtain ⟨C,hc,h⟩ := ih
    obtain ⟨L,hl⟩ := gain_exists
    obtain ⟨M,hm,hF⟩ := H.source (k+j)
    have := hl.1
    refine ⟨stepBound L C (M*(1+C)) j,by unfold stepBound; positivity,?_⟩
    intro n e x z r H he hR hx a ha t ht ht'
    exact step_interior H he hR hl hm hF ha hc.le
      (h H he hR hx (a/2) ⟨half_pos ha.1,(half_le_self ha.1.le).trans ha.2⟩) ht ht'

end FoldExit.Smoothing
