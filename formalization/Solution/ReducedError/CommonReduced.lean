module

public import Solution.ReducedError.FiniteApprox

@[expose] public section

/-! # The common reduced comparison up to and including the earlier contact -/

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
variable {gp : GraphParams p} {fc : FoldChartParams p} {n' : ℕ} {a' : ℝ}

lemma unproject_mild (h : mild p n d s (Icc s T) w f u) :
    mild p 0 d s (Icc s T) w f u :=
  ⟨h.1,h.2.1,fun t ht => ⟨proj_zero _,(h.2.2 t ht).2⟩⟩

lemma root_at (h : Entry S J q₀ n e x z r) (ht : t ∈ Ico 0 T) (hT : T ≤ z.T) :
    Root ip n (z.path t) (T-t) := by
  have hi : t ∈ Ico 0 z.T := ⟨ht.1,ht.2.trans_le hT⟩
  have hi' := Ico_subset_Icc_self hi
  exact ⟨h.red.red.2.2.1 _ hi',red_equilibrium h.red hi',
    by linarith only [hT,h.height hi]⟩

lemma red_difference (h : Entry S J q₀ n e x z r) (h' : Entry S J q₀ 0 e x z' r')
    (hs : s ∈ Icc 0 T) (hT : T ≤ min z.T z'.T) :
    mild p 0 1 s (Icc s T) (z'.path s-z.path s)
      (fun t => slowAt ip 0 (z'.path t)-slowAt ip n (z.path t))
      (fun t => z'.path t-z.path t) :=
  mild_restrict_right zero_le_one hs.1 hs.2 (Incoming.mild_sub
    (mild_mono h'.red.red.2.1 (Icc_subset_Icc_right (le_min_iff.mp hT).2))
    (unproject_mild (mild_mono h.red.red.2.1 (Icc_subset_Icc_right (le_min_iff.mp hT).1))))

def firstContact (p : Model) (m : Family) (n : ℕ) (x : Input) :=
  min (contact p n m x).T (contact p 0 m x).T

lemma common_time (H : IncomingBox ip B m E D S J q₀) (hx : x ∈ ball p B) (n : ℕ) :
    B.b/2 < firstContact p m n x ∧ firstContact p m n x ≤ 1 := by
  have hr (i : ℕ) := H.entry i x hx (E/2) ⟨half_pos H.hE,half_lt_self H.hE⟩
  exact ⟨lt_min (by linarith only [(hr n).red.lo,H.hb.1])
    (by linarith only [(hr 0).red.lo,H.hb.1]),(min_le_left _ _).trans (hr n).time⟩

theorem slow_propagate (H : IncomingBox ip B m E D S J q₀) (hR : Region ip R)
    (hs : smoothBounds p B m E k) (hθ : θ ∈ Ioc 0 (B.b/2)) (j l : ℕ) :
    ∃ K > (0:ℝ), ∀ {n : ℕ} {δ C : ℝ}, 1/q p n^l ≤ δ → ∀ x ∈ ball p B,
      let z := contact p n m x
      let z' := contact p 0 m x
      Sob p j (z'.path θ-z.path θ) C →
      ∀ t ∈ Icc θ (min z.T z'.T), Sob p j (z'.path t-z.path t) (K*(2*δ+C)) := by
  have hθ' : θ ∈ Ioc (0:ℝ) 1 :=
    ⟨hθ.1,by linarith only [hθ.2,H.hb.2,ip.rp.hb_max_one]⟩
  obtain ⟨A,hA,ha⟩ := reduced_regularity H hs hθ' hθ.2 (j+2*l)
  obtain ⟨D₁,_,hd⟩ := reduced_regularity H hs hθ' hθ.2 (j+2)
  obtain ⟨L,hl,hf⟩ := root_source hR hA.le j l
  refine ⟨Real.exp (2*L),Real.exp_pos _,?_⟩
  intro n δ C hδ x hx z z' hw t ht
  let T := min z.T z'.T
  have hT : θ < T := hθ.2.trans_lt (common_time H hx n).1
  have hT' : T ≤ 1 := (common_time H hx n).2
  have hy (i : ℕ) := H.entry i x hx (E/2) ⟨half_pos H.hE,half_lt_self H.hE⟩
  have hm := red_difference (hy n) (hy 0) (show θ ∈ Icc 0 T from ⟨hθ.1.le,hT.le⟩) le_rfl
  have h₁ : Icc 0 T ⊆ Icc 0 z.T := Icc_subset_Icc_right (min_le_left _ _)
  have h₂ : Icc 0 T ⊆ Icc 0 z'.T := Icc_subset_Icc_right (min_le_right _ _)
  have hc := ((hy 0).red.red.2.1.2.1.mono h₂).sub ((hy n).red.red.2.1.2.1.mono h₁)
  refine extend_left (hθ.1.trans hT) hT hc ?_ ⟨hθ.1.le.trans ht.1,ht.2⟩ ht.1
  intro u hu hu'
  refine sob_gronwall ip.rp.fc.fb.hL hl.le ((one_div_pos.mpr (pow_pos (q_pos p n) l)).trans_le hδ)
    ((sub_le_self T hθ.1.le).trans hT') ⟨hu',hu.2⟩ hm hw (A:=D₁+D₁) ?_ ?_
  · intro y hy'
    have hi : y ∈ Icc 0 T := ⟨hθ.1.le.trans hy'.1,hy'.2.trans hu.2.le⟩
    exact sob_sub (hd 0 x hx y (h₂ hi) hy'.1).slow (hd n x hx y (h₁ hi) hy'.1).slow
  intro y hy' M hM
  have hi : y ∈ Ico 0 T := ⟨hθ.1.le.trans hy'.1,hy'.2.trans_lt hu.2⟩
  have hv := Ico_subset_Icc_self hi
  exact hf ⟨sub_pos.mpr hi.2,(sub_le_self T hi.1).trans hT'⟩
    (root_at (hy 0) hi (min_le_right _ _)) (root_at (hy n) hi (min_le_left _ _))
    ((reduced_avg (hy 0).red.red (h₂ hv)).trans (reduced_avg (hy n).red.red (h₁ hv)).symm)
    (ha 0 x hx y (h₂ hv) hy'.1) (ha n x hx y (h₁ hv) hy'.1) hδ hM

end FoldExit.ReducedError
