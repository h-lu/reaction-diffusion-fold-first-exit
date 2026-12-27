module

public import Solution.ReducedError.InteriorLimit

@[expose] public section

/-! # Uniform spatial bounds on the closed incoming interval away from zero -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.ReducedError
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
open FoldExit.Recovery
variable {z' : Contact} {g₀ : Chart}

lemma sob_limit {ι : Type*} {f : Filter ι} [f.NeBot] {u : ι → X} {c : ι → ℝ}
    (hu : Tendsto u f (𝓝 w)) (hc : Tendsto c f (𝓝 C))
    (h : ∀ᶠ i in f, Sob p k (u i) (c i)) : Sob p k w C :=
  ⟨ge_of_tendsto hc (h.mono fun _ hi => hi.nn),fun N =>
    le_of_tendsto_of_tendsto ((weights_continuous p N k).continuousAt.tendsto.comp hu)
      (hc.pow 2) (h.mono fun _ hi => hi.finite N)⟩

lemma extend_left {u : ℝ → X} (hp : 0 < T) (ha : a < T)
    (hu : ContinuousOn u (Icc 0 T))
    (h : ∀ y ∈ Ico 0 T, a ≤ y → Sob p j (u y) C)
    (ht : t ∈ Icc 0 T) (hat : a ≤ t) : Sob p j (u t) C := by
  rcases ht.2.eq_or_lt with rfl|hlt
  · have hsub : Icc 0 t ∈ 𝓝[<] t := mem_of_superset (Ioo_mem_nhdsLT hp) Ioo_subset_Icc_self
    apply sob_limit ((hu t (right_mem_Icc.mpr hp.le)).mono_left
      (nhdsWithin_le_of_mem hsub)) tendsto_const_nhds
    filter_upwards [Ioo_mem_nhdsLT hp,Ioo_mem_nhdsLT ha] with y hy hy'
    exact h y ⟨hy.1.le,hy.2⟩ hy'.1.le
  exact h t ⟨ht.1,hlt⟩ hat

def regularAt (ip : IncomingParams p) (B : Box) (m : Family) (j : ℕ) (a C : ℝ) :=
  ∀ n, ∀ x ∈ ball p B,
    let z := contact p n m x
    let g := buildChart ip.rp.fc n
    ∀ t ∈ Icc 0 z.T, a ≤ t → Fields p j (g.lower (z.path t)) (z.path t) C

theorem reduced_regularity (H : IncomingBox ip B m E D S J q₀)
    (hs : smoothBounds p B m E k) (ha : a ∈ Ioc (0:ℝ) 1) (ha' : a ≤ B.b/2) (j : ℕ) :
    ∃ C > 0, regularAt ip B m j a C := by
  obtain ⟨C,hc,hb⟩ := positive_fields hs ha j
  refine ⟨C,hc,?_⟩
  intro n x hx z g t ht hat
  have hr := input_red H n hx
  have hT : a < z.T := by unfold z; linarith only [hr.lo,H.hb.1,ha']
  have hchart := H.charts n
  rw [H.graph] at hchart
  have hd (y : ℝ) (hy : y ∈ Ico 0 z.T) (hay : a ≤ y) :
      Fields p j (g.lower (z.path y)) (z.path y) C := by
    obtain ⟨hv₀,hv,hu⟩ := interior_live H hx hy
    have h' : ∀ᶠ e in 𝓝[>] (0:ℝ), Fields p j ((m.run n e x).u (y/e))
        ((m.run n e x).v (y/e)) C := by
      filter_upwards [hv₀] with e he
      exact hb n x hx e he.1 (y/e) ⟨div_nonneg hy.1 he.1.1.le,he.2⟩
        (by rwa [mul_div_cancel₀ _ he.1.1.ne'])
    exact ⟨sob_limit (hu (ha.1.trans_le hay)) tendsto_const_nhds (h'.mono fun _ h => h.fast),
      sob_limit hv tendsto_const_nhds (h'.mono fun _ h => h.slow)⟩
  exact ⟨extend_left hr.red.1 hT (hr.lower_cont hchart)
    (fun y hy hy' => (hd y hy hy').fast) ht hat,
    extend_left hr.red.1 hT hr.red.2.1.2.1 (fun y hy hy' => (hd y hy hy').slow) ht hat⟩

end FoldExit.ReducedError
