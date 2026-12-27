module

public import Solution.LocalFlow.LocalizedLayer

@[expose] public section

/-! # Localization in the original entrance norm with a common time interval -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.LocalFlow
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
open FoldExit.Tails
variable {γ α c d₀ : ℝ} {r' : Run}

def nearCenter (p : Model) (b : ℝ) (k : ℕ) (u v : X) (δ : ℝ) :=
  Fields p k (u - flat (center p b)) (v-flat b) δ

def tiny (p : Model) (b d : ℝ) (x : Input) :=
  ‖x.1 - flat (center p b)‖ ≤ d ∧ ‖x.2 - flat b‖ ≤ d

lemma close_fields (h : Entry S J q₀ n e x z r) (hh : 1 ≤ p.h) (hN : 0 < N)
    (ht : t ∈ Icc 0 r.t) (hb : ∀ s ∈ Icc 0 t, FourBounds p n (p.h-1) r e s C)
    (hu : ‖r.u t - flat (center p B.b)‖ ≤ a) (hv : ‖r.v t - flat B.b‖ ≤ a)
    (hx : tiny p B.b (δ/4) x) (hδ : 0 < δ)
    (ha : Real.sqrt (q p N ^ (p.h-1))*a ≤ δ/2) (hc : C/μ p N ≤ δ/4) :
    nearCenter p B.b (p.h-1) (r.u t) (r.v t) δ := by
  obtain ⟨h₁,h₂⟩ := early_tails h hN ht hb (down_tail hh hx.1 N) (down_tail hh hx.2 N)
  have hv' : C/μ p N ≤ δ/2/2 := by linarith only [hc]
  rw [show δ/4 = δ/2/2 by ring] at h₁ h₂
  exact ⟨(local_sob hN hu h₁).mono ((add_le_add ha
      (small_early (half_pos hδ) ht.1 hv')).trans_eq (add_halves _)),
    (local_sob hN hv h₂).mono ((add_le_add ha
      (small_early (half_pos hδ) (mul_nonneg h.he.1.le ht.1) hv')).trans_eq (add_halves _))⟩

def localOn (p : Model) (B : Box) (m : Family) (E d δ : ℝ) :=
  ∀ n, ∀ x ∈ ball p B, tiny p B.b d x → ∀ e ∈ Ioo 0 E, e < d →
    let r := m.run n e x
    ∀ t, 0 ≤ t → e*t ≤ d → t ≤ r.t ∧ nearCenter p B.b (p.h-1) (r.u t) (r.v t) δ

theorem common_time (H : IncomingBox ip B m E D S J q₀) (hh : 1 ≤ p.h)
    (hs : smoothBounds p B m E (p.h-1)) (hb : B.b < ip.R_inc) (hδ : 0 < δ) :
    ∃ d > (0:ℝ), d ≤ B.b/4 ∧ localOn p B m E d δ := by
  obtain ⟨C,_,hw⟩ := hs.1
  obtain ⟨N,hN,hc,_⟩ := (small_fraction ip.rp.fc.fb.hL C
    (by positivity : 0 < δ/4)).exists
  let W := Real.sqrt (q p N ^ (p.h-1))
  have hp : 0 < W := Real.sqrt_pos_of_pos (pow_pos (q_pos p N) _)
  let a := δ/2/W
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨Y⟩ := layer_scale S J B.ρ H.hb hb ha
  let d := min Y.d (δ/4)
  have h₁ : d ≤ Y.d := min_le_left _ _
  have h₂ : d ≤ δ/4 := min_le_right _ _
  have hd : 0 < d := lt_min Y.hd (by positivity)
  refine ⟨d,hd,h₁.trans Y.time,?_⟩
  intro n x hx htiny e he he' r t ht ht'
  let B' : Box := ⟨B.b,B.ρ,min B.r d,min B.δ d⟩
  have hx' : x ∈ ball p B' :=
    ⟨hx.1,le_min hx.2.1 htiny.1,le_min hx.2.2 htiny.2⟩
  have hr : B'.r ≤ B.r := min_le_left _ _
  have hv : B'.δ ≤ B.δ := min_le_left _ _
  have H' := H.restrict hr hv (show E ∈ Ioc 0 E from ⟨H.hE,le_rfl⟩)
  have hh' : Entry S J q₀ n e x (contact p n m x) (m.run n e x) := H.entry n x hx e he
  obtain ⟨hle,hu,hv'⟩ := layer_proximity (B:=B') Y (H'.entry n x hx' e he) hh hx'
    ((min_le_right _ _).trans h₁) ((min_le_right _ _).trans h₁)
    (he'.trans_le h₁) ht (ht'.trans h₁)
  refine ⟨hle,close_fields hh' hh hN ⟨ht,hle⟩
    (fun s hs => hw n x hx e he s ⟨hs.1,hs.2.trans hle⟩) hu hv'
    ⟨htiny.1.trans h₂,htiny.2.trans h₂⟩ hδ ?_ hc⟩
  exact (mul_div_cancel₀ _ hp.ne').le

end FoldExit.LocalFlow
