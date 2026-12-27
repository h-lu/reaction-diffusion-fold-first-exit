module

public import Solution.Tails.SourceApprox

@[expose] public section

/-! # Uniform smallness of the high reaction modes over compact data -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Tails
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity MeasureTheory
variable {p : Model} {k i j n N : ℕ} {d s t T C L A K M R e : ℝ}
    {w y : X} {u v f g : ℝ → X}
variable {a : ℝ}
open FoldExit.Inner
variable {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
  {J : LagRates} {q₀ E : ℝ} {x : Input} {r : Run} {z : Contact} {m : Family}
open FoldExit.Smoothing
variable {l : ℕ} {b β θ : ℝ}
variable {φ : Reaction} {w' y' : X} {e' : ℝ}
variable {U : Set Input} {δ : ℝ}

def compactSource (p : Model) (B : Box) (m : Family) (E : ℝ) (U : Set Input) (k : ℕ)
    (φ : Reaction) :=
  ∀ δ > (0:ℝ), ∀ᶠ N in atTop, ∀ n, ∀ x ∈ U ∩ ball p B, ∀ e ∈ Ioo 0 E,
    let r := m.run n e x
    ∀ t ∈ Icc 0 r.t, Sob p k (high N (react p φ e (r.u t) (r.v t))) δ

lemma compact_source (H : IncomingBox ip B m E D S J q₀) (hR : Region ip R)
    (heR : E ≤ R) (h : smoothBounds p B m E k) (ha : smallTails p B m E U k)
    (hφ : regularOn φ R) : compactSource p B m E U k φ := by
  obtain ⟨A,hA,hb⟩ := h.1
  obtain ⟨M,hM,L,_,h₁⟩ := projected_tail ip.rp.fc.fb.hL hφ ip.hR_inc_pos.le hR.cover k hA.le
  intro δ hδ
  obtain ⟨i,hi,h₂⟩ := ((eventually_gt_atTop 0).and
    (ha (δ/2/M) (by positivity))).exists
  filter_upwards [small_fraction ip.rp.fc.fb.hL (L*(1+A*q p i)) (half_pos hδ)] with N hN
  intro n x hx e he r t ht
  have hw := h₂ n x hx e he t ht
  obtain ⟨hu,hv⟩ := (H.entry n x hx.2 e he).small_fields t ht
  have hr : Range p R ip.R_inc e (r.u t) (r.v t) :=
    ⟨hR.cover,by rw [abs_of_pos he.1]; exact he.2.le.trans heR,hu.le,hv.le⟩
  refine (h₁ hi hr (hb n x hx.2 e he t ht).fields hw).mono ?_
  rw [mul_div_cancel₀ _ hM.ne']
  exact (add_le_add le_rfl hN.2.2).trans_eq (add_halves _)

lemma high_slow {u v : X} (h : Sob p k (high N (react p p.g e u v)) A) :
    Sob p k (high N (G p n e u v)) A := by
  have he : high N (G p n e u v) = proj n (high N (react p p.g e u v)) := by
    have hf (a : ℝ) : highMap N (flat a) = 0 := by rw [high_apply,high,proj_flat,sub_self]
    rw [G,← high_apply,map_add,hf,zero_add,high_apply,high_project,Q,← high_apply,map_sub,hf,sub_zero,
      high_apply]
    rfl
  rw [he]
  exact sob_proj h _

def uniformSmall (p : Model) (B : Box) (m : Family) (E : ℝ) (U : Set Input) (k : ℕ) :=
  ∀ δ > (0:ℝ), ∀ᶠ N in atTop, ∀ n, ∀ x ∈ U ∩ ball p B, ∀ e ∈ Ioo 0 E,
    let r := m.run n e x
    ∀ t ∈ Icc 0 r.t, FourTails p N n k r e t δ

theorem compact_four (H : IncomingBox ip B m E D S J q₀) (hR : Region ip R)
    (heR : E ≤ R) (h : smoothBounds p B m E k) (ha : smallTails p B m E U k) :
    uniformSmall p B m E U k := by
  intro δ hδ
  filter_upwards [ha δ hδ,compact_source H hR heR h ha hR.fast δ hδ,
    compact_source H hR heR h ha hR.slow δ hδ] with N hN hf hg
  intro n x hx e he r t ht
  have hw := hN n x hx e he t ht
  refine ⟨hw.fast,hw.slow,?_,high_slow (hg n x hx e he t ht)⟩
  rw [F,high_project]
  exact sob_proj (hf n x hx e he t ht) n

end FoldExit.Tails
