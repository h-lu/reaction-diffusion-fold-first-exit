module

public import Solution.ReducedError.ReducedRegularity

@[expose] public section

/-! # Fixed-rank transfer of the restart error for all four entrance cases -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.ReducedError
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity MeasureTheory
variable {p : Model} {k i j n N : ℕ} {d s t T C L A K M R e : ℝ}
    {w y : X} {u v f g : ℝ → X}
variable {a : ℝ}
open FoldExit.Inner hiding amplitude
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
open FoldExit.Recovery
variable {z' : Contact} {g₀ : Chart}

lemma amplitude_limit (p : Model) (n l : ℕ) (I : Branch) (C : ℝ) :
    Tendsto (fun e => amplitude p n l e I C) (𝓝[>] 0) (𝓝 (amplitude p n l 0 I C)) := by
  unfold amplitude
  refine Tendsto.add_const _ (Tendsto.const_mul _ ?_)
  unfold entryRate
  cases hi : I.idx with
  | none => exact zero_time.div_const _
  | some i => exact (zero_time.div_const _).const_add _

lemma rate_at_zero (h : I.idx = some i) (p : Model) (n l : ℕ) (C : ℝ) :
    amplitude p n l 0 I C = C*rate p n i+1/q p n^l := by
  simp only [amplitude,entryRate_eq h,resolution,zero_div,add_zero]

lemma affine_at_zero (h : I.idx = none) (p : Model) (n l : ℕ) (C : ℝ) :
    amplitude p n l 0 I C = 1/q p n^l := by
  simp only [amplitude,entryRate_affine h,zero_div,mul_zero,zero_add]

def redFast (ip : IncomingParams p) (n : ℕ) (z : Contact) (t : ℝ) :=
  (buildChart ip.rp.fc n).lower (z.path t)

def redDistance (ip : IncomingParams p) (n j : ℕ) (z z' : Contact) (t C : ℝ) :=
  Fields p j (redFast ip 0 z' t - redFast ip n z t) (z'.path t - z.path t) C

theorem reduced_restart (H : IncomingBox ip B m E D S J q₀)
    (ht : θ ∈ Ioc 0 (B.b/2)) (hd : 0 < d₀)
    (hb : sectionEstimate p B m E d₀ θ I j l M) (hn : Large p n) (hc : 0 ≤ C)
    (h : tailEstimate p B m E U (p.h-1) 2 n C) (hx : x ∈ U ∩ ball p B) (hx' : tiny p B.b d₀ x) :
    redDistance ip n j (contact p n m x) (contact p 0 m x) θ (M*amplitude p n l 0 I C) := by
  have hh (i : ℕ) : θ ∈ Ico 0 (contact p i m x).T :=
    ⟨ht.1.le,by linarith only [ht.2,H.hb.1,(input_red H i hx.2).lo]⟩
  obtain ⟨_,hv,hu⟩ := interior_live H hx.2 (hh n)
  obtain ⟨_,hv',hu'⟩ := interior_live H hx.2 (hh 0)
  have hy : ∀ᶠ e in 𝓝[>] (0:ℝ), atDistance p j (m.run n e x) (m.run 0 e x) (θ/e)
      (M*amplitude p n l e I C) := by
    filter_upwards [Ioo_mem_nhdsGT H.hE,Ioo_mem_nhdsGT hd,Ioo_mem_nhdsGT one_pos]
      with e he he' he₁
    exact (hb hn hc h x hx hx' e he he'.2 he₁.2.le).2
  have hm := (amplitude_limit p n l I C).const_mul M
  exact ⟨sob_limit ((hu' ht.1).sub (hu ht.1)) hm (hy.mono fun _ he => he.fast),
    sob_limit (hv'.sub hv) hm (hy.mono fun _ he => he.slow)⟩

end FoldExit.ReducedError
