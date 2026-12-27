module

public import Solution.Recovery.AmbientRecovery

public section

/-! # Uniform higher-order control of projected reaction differences -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Recovery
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
open FoldExit.LocalFlow
variable {v₀ u₀ z₀ w₀ : X}
open FoldExit.Dual
variable {F G H U₁ V₁ F₁ G₁ : ℝ → ℝ} {σ τ η₀ : ℝ}
open FoldExit.Convolution
variable {P : ℝ × ℝ → Prop} {B₁ B₂ A₁ A₂ : ℝ}
variable {i₁ i₂ : Kind}
variable {I : Branch}
open FoldExit.Leakage

lemma actual_range (H : IncomingBox ip B m E D S J q₀) (hR : Region ip R)
    (heR : E ≤ R) (hx : x ∈ ball p B) (he : e ∈ Ioo 0 E)
    (ht : t ∈ Icc 0 (m.run n e x).t) :
    Range p R ip.R_inc e ((m.run n e x).u t) ((m.run n e x).v t) := by
  obtain ⟨hu,hv⟩ := (H.entry n x hx e he).small_fields t ht
  exact ⟨hR.cover,by rw [abs_of_pos he.1]; exact he.2.le.trans heR,hu.le,hv.le⟩

lemma positive_lip (H : IncomingBox ip B m E D S J q₀) (hR : Region ip R)
    (heR : E ≤ R) (hs : smoothBounds p B m E k) (ha : a ∈ Ioc (0:ℝ) 1) (j : ℕ) :
    ∃ L > (0:ℝ), ∀ n, ∀ x ∈ ball p B, ∀ e ∈ Ioo 0 E,
      let r := m.run n e x
      let r' := m.run 0 e x
      ∀ t ∈ Icc 0 (min r.t r'.t), a ≤ e*t →
      ∀ C, atDistance p j r r' t C →
        Fields p j (driftU p n e r r' t) (driftV p n e r r' t) (L*C) := by
  obtain ⟨A,hA,hb⟩ := positive_fields hs ha j
  have hL := ip.rp.fc.fb.hL
  obtain ⟨l₁,h₁,hf⟩ := field_lip hL hR.fast ip.hR_inc_pos.le hR.cover j hA.le
  obtain ⟨l₂,h₂,hg⟩ := field_lip hL hR.slow ip.hR_inc_pos.le hR.cover j hA.le
  refine ⟨max l₁ l₂,h₁.trans_le (le_max_left _ _),?_⟩
  intro n x hx e he r r' t ht hat C hd
  have ht₁ : t ∈ Icc 0 r.t := ⟨ht.1,(le_min_iff.mp ht.2).1⟩
  have ht₂ : t ∈ Icc 0 r'.t := ⟨ht.1,(le_min_iff.mp ht.2).2⟩
  have hu := actual_range H hR heR hx he ht₁
  have hv := actual_range H hR heR hx he ht₂
  have h := hb n x hx e he t ht₁ hat
  have h' := hb 0 x hx e he t ht₂ hat
  have hc := hd.fast.nn
  rw [drift_u_eq,drift_v_eq]
  exact ⟨(sob_proj (hf hu hv h h' hd) n).mono (mul_le_mul_of_nonneg_right (le_max_left _ _) hc),
    (sob_proj (sob_Q (hg hu hv h h' hd)) n).mono
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hc)⟩

lemma interior_sob (hK : Gain K) (he : 0 < e) (hd : e ≤ d) (hs : 0 ≤ s) (ht : t ≤ T)
    (hτ : τ ∈ Ioc (0:ℝ) 1) (h : τ ≤ e*(t-s)) (hm : 0 ≤ M)
    (hu : mild p n d 0 (Icc 0 T) w f u) (hf : ContinuousOn f (Icc 0 T))
    (hb : ∀ x ∈ Icc s T, Sob p j (u x) A ∧ Sob p j (f x) (d*M)) :
    Sob p (j+1) (u t) (K*(diffusionFactor τ*A + 3*M)) := by
  obtain ⟨b,hb',hbt,heq,hsub⟩ := short_interval he hd ht hτ.1 h
  have hd' := he.trans_le hd
  have hh := mild_restrict_right hd'.le (hs.trans hb'.1) hbt.le
    (mild_mono hu (Icc_subset_Icc_right ht))
  have hy := hK.2 hd' hbt (heq.le.trans hτ.2) hm hh
    (hf.mono (hsub.trans (Icc_subset_Icc_left hs))) (fun x hx => (hb x (hsub hx)).2)
    (hb b (hsub (left_mem_Icc.mpr hbt.le))).1
  rwa [heq] at hy

lemma retained_fields (h : atDistance p j r r' t C)
    (hd : Fields p (j+1) (high n (r'.u t)) (high n (r'.v t)) A) :
    Fields p j (errU n r r' t) (errV n r r' t) (C+A) := by
  have hu := sob_sub h.fast (hd.fast.drop (Nat.le_succ _))
  have hv := sob_sub h.slow (hd.slow.drop (Nat.le_succ _))
  rw [split_u n,add_sub_cancel_right] at hu
  rw [split_v n,add_sub_cancel_right] at hv
  exact ⟨hu,hv⟩

end FoldExit.Recovery
