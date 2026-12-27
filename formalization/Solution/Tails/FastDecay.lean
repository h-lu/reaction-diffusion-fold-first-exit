module

public import Solution.Tails.HeatTail

@[expose] public section

/-! # Two distinct diffusion times for the omitted fast modes -/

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

def fastWeight (p : Model) (N l : ℕ) (e t : ℝ) :=
  Real.exp (-μ p N*(t/2)) + decay p N l (e*t) / μ p N

lemma fast_tails (h : Entry S J q₀ n e x z r) (hN : 0 < N) (ht : t ∈ Icc 0 r.t)
    (hb : ∀ s ∈ Icc (t/2) t, FourTails p N n k r e s (C*decay p N l (e*t))) :
    Sob p k (high N (r.u t)) (C * fastWeight p N l e t) := by
  have hs := half_le_self ht.1
  have ha := hb _ (left_mem_Icc.mpr hs)
  have hd := ha.fast.nn
  have hC := nonneg_of_mul_nonneg_left hd (decay_pos p N l (slow_time h ht).1)
  have hu := mild_restrict_right zero_le_one (div_nonneg ht.1 two_pos.le) hs (h.stopped.mild ht.2).1
  have hf := high_mild ip.rp.fc.fb.hL hN one_pos hs hd hu
    (ha.fast.mono (mul_le_of_le_one_right hC (decay_le _ _ _ (slow_time h ht).1)))
    (fun s hs => by rw [one_mul]; exact (hb s hs).F)
  rwa [one_mul,show t-t/2 = t/2 by ring, mul_comm _ C,mul_div_assoc,← mul_add] at hf

def fastOn (p : Model) (B : Box) (m : Family) (E : ℝ) (k l : ℕ) (C : ℝ) :=
  ∀ n, ∀ x ∈ ball p B, ∀ e ∈ Ioo 0 E, let r := m.run n e x
    ∀ t ∈ Icc 0 r.t, ∀ N > 0, Sob p k (high N (r.u t)) (C * fastWeight p N l e t)

theorem two_clocks (H : IncomingBox ip B m E D S J q₀) (h : smoothBounds p B m E k)
    (l : ℕ) : ∃ C > (0:ℝ), tailsOn p B m E k l C ∧ fastOn p B m E k l C := by
  obtain ⟨C,hc,hb⟩ := slow_decay H h l
  refine ⟨C,hc,hb,?_⟩
  intro n x hx e he r t ht N hN
  exact fast_tails (H.entry n x hx e he) hN ht (fun s hs => hb n x hx e he t ht s hs N)

lemma early_tails (h : Entry S J q₀ n e x z r) (hN : 0 < N) (ht : t ∈ Icc 0 r.t)
    (hb : ∀ s ∈ Icc 0 t, FourBounds p n k r e s C)
    (hu : Sob p k (high N (down p x.1)) A) (hv : Sob p k (high N (down p x.2)) A) :
    Sob p k (high N (r.u t)) (Real.exp (-μ p N*t)*A + C/μ p N) ∧
    Sob p k (high N (r.v t)) (Real.exp (-μ p N*(e*t))*A + C/μ p N) := by
  have hp (w : X) (hw : Sob p k (high N w) A) : Sob p k (high N (proj n w)) A := by
    have he : high N (proj n w) = proj n (high N w) := by
      ext j
      simp only [high_mode,proj_apply]
      split_ifs <;> rfl
    rw [he]
    exact sob_proj hw _
  obtain ⟨h₁,h₂⟩ := h.stopped.mild ht.2
  have hc := (hb _ (right_mem_Icc.mpr ht.1)).fields.fast.nn
  constructor
  · simpa only [one_mul,sub_zero] using high_mild ip.rp.fc.fb.hL hN one_pos ht.1 hc h₁
      (hp _ hu) (fun s hs => by rw [one_mul]; exact high_bound (hb s hs).sources.fast N)
  simpa only [sub_zero] using high_mild ip.rp.fc.fb.hL hN h.he.1 ht.1 hc h₂
    (hp _ hv) (fun s hs => by
      rw [← high_apply,map_smul,high_apply]
      simpa only [abs_of_pos h.he.1] using sob_smul (high_bound (hb s hs).sources.slow N) e)

end FoldExit.Tails
