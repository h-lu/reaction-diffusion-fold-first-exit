module

public import Solution.Positive.PairHeat

public section

/-! # Restarts and projections of a two-component mild equation -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Positive
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Packets
open FoldExit.Separation hiding mass
open FoldExit.Convolution FoldExit.LocalFlow FoldExit.Dual FoldExit.Leakage
open FoldExit.Tails MeasureTheory
variable {γ L A M T D : ℝ} {r₁ r₂ : Run} {u₀ v₀ : X} {U V f g₁ : ℝ → X}
  {P R Y Z : ℝ → ℝ} {J : Upper.Context h}
open FoldExit.Homogeneous
open FoldExit.Injection
variable {u' v' z z' ξ η : X} {u₁ v₁ : ℝ → X} {N₀ : ℕ} {τ : ℝ}
variable {D₀ : ℝ} {F₁ G₁ F₂ G₂ : ℝ → ℝ} {a₁ b₁ : ℝ → X} {y₀ : X}
open FoldExit.Impulse
open FoldExit.Deep FoldExit.SmoothInput
variable {σ : ℝ} {X₁ X₂ : ℝ → X}
variable {ys : ℕ → Input} {tr : ∀ i : ℕ, Kick.Trial p (e i) (τ/e i) w}
open FoldExit.Kick FoldExit.Recovery
variable {R₀ : ℝ} {ψ : Reaction}
open FoldExit.Regularize
variable {z₁ z₂ : ℝ → X}
variable {seqU : ℕ → ℝ → X}
open FoldExit.Sensitivity
variable {W : Sensitivity.Domain ip B m}
variable {lam : Option ℝ} {hl : 0 < p.L}
open FoldExit.Relaxation
variable {d₁ d₂ T₀ T₁ d₀ : ℝ} {a₀ b₀ : Input} {r₀ : Run}
  {Y₁ Y₂ F₀ G₀ : ℝ → Input} {A₀ A₁ : ℝ → Input →L[ℝ] Input}

lemma from_pair (he : 0 < ε) (ht : s ≤ T) (hc : ContinuousOn F₀ (Icc s T))
    (hu : mild p 0 1 s (Icc s T) x.1 (fun t => (F₀ t).1) (fun t => (Y₁ t).1))
    (hv : mild p 0 ε s (Icc s T) x.2 (fun t => (F₀ t).2) (fun t => (Y₁ t).2)) :
    PairMild p ε s T x F₀ Y₁ := by
  refine ⟨he,ht,hu.2.1.prodMk hv.2.1,hc,?_⟩
  intro t ht
  rw [pair_split p he.le hc ht]
  exact Prod.ext (hu.2.2 t ht).2.2 (hv.2.2 t ht).2.2

lemma PairMild.project (P : PairMild p ε s T x F₀ Y₁) :
    mild p 0 1 s (Icc s T) x.1 (fun t => (F₀ t).1) (fun t => (Y₁ t).1) ∧
    mild p 0 ε s (Icc s T) x.2 (fun t => (F₀ t).2) (fun t => (Y₁ t).2) := by
  have h (t : ℝ) (ht : t ∈ Icc s T) := P.eqn _ ht
  have hint {D t : ℝ} {g : ℝ → X} (hd : 0 ≤ D) (hg : ContinuousOn g (Icc s T))
      (ht : t ∈ Icc s T) :
      IntervalIntegrable (fun r => heat p (D*(t-r)) (g r)) volume s t :=
    (continuousOn_heat_apply_pair p (A:=Icc s t) (s:=fun r => D*(t-r)) (by fun_prop)
      (fun _ hr => mul_nonneg hd (sub_nonneg.mpr hr.2))
      (hg.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
  refine ⟨⟨congrArg Prod.fst P.start,P.cont.fst,?_⟩,
    ⟨congrArg Prod.snd P.start,P.cont.snd,?_⟩⟩
  · intro r hr
    have h' := h r hr
    rw [pair_split p P.pos.le P.source hr] at h'
    exact ⟨proj_zero _,hint zero_le_one P.source.fst hr,congrArg Prod.fst h'⟩
  · intro r hr
    have h' := h r hr
    rw [pair_split p P.pos.le P.source hr] at h'
    exact ⟨proj_zero _,hint P.pos.le P.source.snd hr,congrArg Prod.snd h'⟩

lemma PairMild.restrict (P : PairMild p ε s T x F₀ Y₁) (ha : s ≤ a) (hab : a ≤ b)
    (hb : b ≤ T) : PairMild p ε a b (Y₁ a) F₀ Y₁ :=
  from_pair P.pos hab (P.source.mono (Icc_subset_Icc ha hb))
    (mild_restrict_right zero_le_one ha hab (mild_mono P.project.1 (Icc_subset_Icc_right hb)))
    (mild_restrict_right P.pos.le ha hab (mild_mono P.project.2 (Icc_subset_Icc_right hb)))

lemma PairMild.shorten (P : PairMild p ε s T x F₀ Y₁) (ht : t ∈ Icc s T) :
    PairMild p ε s t x F₀ Y₁ := by
  have h := P.restrict le_rfl ht.1 ht.2
  rwa [P.start] at h

end FoldExit.Positive
