module

public import Solution.Dual.MapMild

@[expose] public section

/-! # Exact mild equations for retained differences, PDE minus Galerkin -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Dual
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

def errU (n : ℕ) (r r' : Run) (t : ℝ) := proj n (r'.u t) - r.u t
def errV (n : ℕ) (r r' : Run) (t : ℝ) := proj n (r'.v t) - r.v t

def driftU (p : Model) (n : ℕ) (e : ℝ) (r r' : Run) (t : ℝ) :=
  proj n (F p 0 e (r'.u t) (r'.v t)) - F p n e (r.u t) (r.v t)

def driftV (p : Model) (n : ℕ) (e : ℝ) (r r' : Run) (t : ℝ) :=
  proj n (G p 0 e (r'.u t) (r'.v t)) - G p n e (r.u t) (r.v t)

structure Difference (p : Model) (n : ℕ) (e T : ℝ) (r r' : Run) : Prop where
  pos : 0 < e
  fast : mild p n 1 0 (Icc 0 T) 0 (driftU p n e r r') (errU n r r')
  slow : mild p n e 0 (Icc 0 T) 0 (fun t => e • driftV p n e r r' t) (errV n r r')
  contF : ContinuousOn (driftU p n e r r') (Icc 0 T)
  contG : ContinuousOn (fun t => e • driftV p n e r r' t) (Icc 0 T)

theorem retained {z' : Contact} (h : Entry S J q₀ n e x z r) (h' : Entry S J q₀ 0 e x z' r')
    (ht : T ≤ min r.t r'.t) : Difference p n e T r r' := by
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp ht
  obtain ⟨hu,hv⟩ := h.stopped.mild h₁
  obtain ⟨hu',hv'⟩ := h'.stopped.mild h₂
  rw [proj_zero] at hu' hv'
  have he := h.he.1
  have hfu := FoldExit.PDE.mild_sub (I:=Icc 0 T) zero_le_one (fun _ hs => hs.1)
    (projected_mild zero_le_one hu' n) hu
  have hfv := FoldExit.PDE.mild_sub (I:=Icc 0 T) he.le (fun _ hs => hs.1) (projected_mild he.le hv' n) hv
  obtain ⟨hf,hg⟩ := continuous_source h
  obtain ⟨hf',hg'⟩ := continuous_source h'
  have hcf := (projCLM n).continuous.comp_continuousOn (hf'.mono (Icc_subset_Icc_right h₂))
  have hcg := (projCLM n).continuous.comp_continuousOn (hg'.mono (Icc_subset_Icc_right h₂))
  refine ⟨he,hfu,?_,?_,?_⟩
  · unfold errV
    simpa only [driftV,smul_sub,← projCLM_eq_proj,map_smul] using hfv
  · unfold driftU
    simpa only [Function.comp_def,projCLM_eq_proj,Pi.sub_def] using
      hcf.sub (hf.mono (Icc_subset_Icc_right h₁))
  simpa only [driftV,Function.comp_def,← projCLM_eq_proj,Pi.sub_def,smul_sub,map_smul] using
    hcg.sub (hg.mono (Icc_subset_Icc_right h₁))

lemma split_u (n : ℕ) (r r' : Run) (t : ℝ) :
    r'.u t - r.u t = errU n r r' t + high n (r'.u t) := by unfold errU high; abel

lemma split_v (n : ℕ) (r r' : Run) (t : ℝ) :
    r'.v t - r.v t = errV n r r' t + high n (r'.v t) := by unfold errV high; abel

lemma Q_project (n : ℕ) (w : X) : Q (proj n w) = proj n (Q w) := by
  ext i
  simp only [Q_apply,proj_apply]
  split_ifs <;> rfl

lemma drift_u_eq (p : Model) (n : ℕ) (e : ℝ) (r r' : Run) (t : ℝ) :
    driftU p n e r r' t =
      proj n (react p p.f e (r'.u t) (r'.v t) - react p p.f e (r.u t) (r.v t)) := by
  rw [driftU,F,F,proj_zero,← projCLM_eq_proj n (react _ _ _ _ _ - _),map_sub]
  simp only [projCLM_eq_proj,react]

lemma drift_v_eq (p : Model) (n : ℕ) (e : ℝ) (r r' : Run) (t : ℝ) :
    driftV p n e r r' t =
      proj n (Q (react p p.g e (r'.u t) (r'.v t) - react p p.g e (r.u t) (r.v t))) := by
  rw [driftV,G,G,proj_zero,← projCLM_eq_proj,map_add,projCLM_eq_proj,proj_flat,
    add_sub_add_left_eq_sub,← QCLM_eq_Q (react _ _ _ _ _ - _),map_sub,← projCLM_eq_proj n
      (QCLM _ - _),map_sub]
  simp only [QCLM_eq_Q,projCLM_eq_proj,react]

end FoldExit.Dual
