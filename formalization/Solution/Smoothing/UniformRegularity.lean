module

public import Solution.Smoothing.InteriorOrder

@[expose] public section

/-! # Simultaneous control of both fields and both sources -/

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

structure FourBounds (p : Model) (n k : ℕ) (r : Run) (e t C : ℝ) : Prop where
  fields : Fields p k (r.u t) (r.v t) C
  sources : Fields p k (F p n e (r.u t) (r.v t)) (G p n e (r.u t) (r.v t)) C

lemma FourBounds.mono (h : FourBounds p n k r e t C) (hh : C ≤ A) :
    FourBounds p n k r e t A :=
  ⟨h.fields.mono hh,h.sources.mono hh⟩

lemma extend_fields (h : Entry S J q₀ n e x z r) (hR : e ≤ R)
    (hm : 0 < M) (hF : sourceControl ip R k M)
    (hu : atTime p k r t (C*A)) (ha : 1 ≤ A) (ht : t ∈ Icc 0 r.t) :
    FourBounds p n k r e t (max C (M*(1+C))*A) := by
  refine ⟨hu.mono (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans ha)),
    (source_at h hR hF ht hu).mono ?_⟩
  rw [max_mul_of_nonneg _ _ (zero_le_one.trans ha)]
  apply le_trans _ (le_max_right _ _)
  rw [mul_assoc M,add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add_left ha _) hm.le

def smoothBounds (p : Model) (B : Box) (m : Family) (E : ℝ) (k : ℕ) :=
  (∃ C > (0:ℝ), ∀ n, ∀ x ∈ ball p B, ∀ e ∈ Ioo 0 E,
    let r := m.run n e x
    ∀ t ∈ Icc 0 r.t, FourBounds p n k r e t C) ∧
  ∀ j : ℕ, ∃ C > (0:ℝ), ∀ n, ∀ x ∈ ball p B, ∀ e ∈ Ioo 0 E,
    let r := m.run n e x
    ∀ a ∈ Ioc (0:ℝ) 1, ∀ t ∈ Icc 0 r.t, a ≤ e*t →
      FourBounds p n (k+j) r e t (C*factor a^j)

theorem uniform_regularity (H : Region ip R) (h : IncomingBox ip B m E D S J q₀)
    (hE : E ≤ 1) (hR : E ≤ R) (hA : 0 ≤ A)
    (hx : ∀ x ∈ ball p B, atInput p k x A) : smoothBounds p B m E k := by
  constructor
  · obtain ⟨C,hc,hb⟩ := initial_order (S:=S) (J:=J) (q₀:=q₀) H hA k
    obtain ⟨M,hm,hF⟩ := H.source k
    refine ⟨max C (M*(1+C)),hc.trans_le (le_max_left _ _),?_⟩
    intro n x hi e he r t ht
    have hy := h.entry n x hi e he
    have he' := he.2.le.trans hR
    have hf := hb hy he' (hx _ hi) t ht
    simpa only [mul_one] using extend_fields hy he' hm hF (C:=C) (A:=1)
      (by simpa only [mul_one] using hf) le_rfl ht
  intro j
  obtain ⟨C,hc,hb⟩ := interior_order (S:=S) (J:=J) (q₀:=q₀) H hA k j
  obtain ⟨M,hm,hF⟩ := H.source (k+j)
  refine ⟨max C (M*(1+C)),hc.trans_le (le_max_left _ _),?_⟩
  intro n x hi e he r a ha t ht hat
  have hy := h.entry n x hi e he
  have he' := he.2.le.trans hR
  exact extend_fields hy he' hm hF (hb hy (he.2.le.trans hE) he' (hx _ hi) a ha t ht hat)
    (one_le_pow₀ (factor_one ha)) ht

theorem entrance_regularity (hh : 1 ≤ p.h) (H : Region ip R)
    (h : IncomingBox ip B m E D S J q₀) (hE : E ≤ 1) (hR : E ≤ R) (hr : 0 ≤ B.r) :
    smoothBounds p B m E (p.h-1) :=
  uniform_regularity H h hE hR
    ((add_nonneg hr (abs_nonneg (center p B.b))).trans (le_max_left _ _))
    (fun _ hx => at_entrance hh hx)

end FoldExit.Smoothing
