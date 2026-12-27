module

public import Solution.SmoothInput.RapidBackground

@[expose] public section

/-! # From pair response estimates to the open tests for a fixed smooth input -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.SmoothInput
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Sensitivity FoldExit.Sampling FoldExit.Separation
variable {W : Domain ip B m} {J : Upper.Context h} {lam : Option ℝ} {hl : 0 < p.L}
  {z z' : ℕ → X} {uₙ : ℕ → X} {T M E' σ : ℝ} {R : ℕ → X → ℝ → Exit}
variable {U : Set X} {F : ℕ → X → ℝ → Exit}
variable {A : Airy} {D : ℕ → Input → Exit} {Y : ℝ} {r₁ r₂ : Run}
variable {H₀ : ℕ} {P : ℝ → Exit}
open FoldExit.Tails
variable {Z : Contact} {n₀ : ℕ}
open FoldExit.Accuracy
variable {B₁ : LagBall ip} {S : StripData ip B₁ B.b} {J₁ : LagRates} {q₀ : ℝ} {Z' : Contact}

/-- The extra omitted modes stay in the same comparison region at large ranks. -/
def room (p : Model) (B : Box) (a b : ℝ) (v : X) :=
  ∀ H > p.h, ∀ᶠ n in atTop,
    (flat a,v+wave p H n 1 1) ∈ ball p B ∧
      LocalFlow.tiny p B.b b (flat a,v+wave p H n 1 1)

def laws (hl : 0 < p.L) (B : Box) (m : Family) (b E : ℝ) (H₀ : ℕ) :=
  p.h < H₀ ∧ ∀ (a : ℝ) (v : X), (flat a,v) ∈ ball p B → LocalFlow.tiny p B.b b (flat a,v) →
    smooth p v → room p B a b v → ∃ P, ∀ H ≥ H₀, ResponseLaw hl B m a E H v P

lemma Patch.tiny (Q : Patch hl B m a δ U) (ha : |a-center p B.b| < b)
    (hd : δ ≤ b) (hv : v ∈ U) (hm : avg v = B.b) :
    LocalFlow.tiny p B.b b (flat a,v) :=
  ⟨((flat_distance _ _).trans_lt ha).le,(Q.near v hv hm).1.le.trans hd⟩

lemma Patch.room (Q : Patch hl B m a δ U) (ha : |a-center p B.b| < b)
    (hd : δ ≤ b) (hv : v ∈ U) (hm : avg v = B.b) : room p B a b v := by
  intro H hH
  have ht := (((wave_small hl hH zero_le_one 1).const_add v).sub_const (flat B.b)).norm
  rw [add_zero] at ht
  have hb := (Q.near v hv hm).1.trans_le hd
  filter_upwards [Q.boosted hH,ht.eventually (gt_mem_nhds hb)] with n hn hn'
  exact ⟨hn v hv hm,(Q.tiny ha hd hv hm).1,le_of_lt hn'⟩

lemma response_tests (J : Upper.Context h) (hr : B.δ < W.radius) (q : Interval h E')
    (L : laws hl B m b E' H₀) (Q : Patch hl B m a δ U)
    (ha : |a-center p B.b| < b) (hd : δ ≤ b) :
    Tests p B.b E' U (centered hl B m a) (reference hl B m a H₀) := by
  refine ⟨hl,h.hh,Q.area,?_,?_⟩
  · intro v hv hm n hn
    exact centered_stable hl J hr q Q.inside (Q.inside v hv hm) hn
  intro v hv hm hf
  have hx := Q.inside v hv hm
  have ht := Q.tiny ha hd hv hm
  have hs := finite_smooth p hf
  have hb := rapid_background J q hx (regular_pair h.hh hs a) ht
  obtain ⟨P,hP⟩ := L.2 a v hx ht hs (Q.room ha hd hv hm)
  refine ⟨reference_stable J hr q Q L.1,1,one_pos,?_⟩
  filter_upwards [eventually_ge_atTop H₀] with H hH σ hσ
  have h₁ := (hP H hH).compare (hP H₀ le_rfl) h hr hx (half_pos hσ)
  have h₂ := centered_comparison q Q hr (L.1.trans_le hH) hv hm hf hb (half_pos hσ)
  filter_upwards [h₁] with i hi
  filter_upwards [hi,h₂] with n hn hn'
  exact (hn'.add hn).enlarge (add_halves σ).le

lemma Patch.fixed_input (Q : Patch hl B m a δ U) (J : Upper.Context h)
    (hr : B.δ < W.radius) (q : Interval h E') (L : laws hl B m b E' H₀)
    (ha : |a-center p B.b| < b) (hd : δ ≤ b) :
    ∃ v ∈ U, avg v = B.b ∧ smooth p (down p v) ∧ ∃ N : ℕ → ℕ,
      StrictMono N ∧ (∀ k, 0 < N k ∧ 0 < energy p (N k) v) ∧
      joint p B m (flat a,v) N (profile hl B m a v) ∧
      iterated p B m (flat a,v) N (profile hl B m a v) E' := by
  obtain ⟨u,hu,hu',hf⟩ := Q.seed
  obtain ⟨v,hv,hm,hs,N,φ,e,hy⟩ := (response_tests J hr q L Q ha hd).select hf hu' hu
  have hx := Q.inside v hv hm
  obtain ⟨P,hP⟩ := L.2 a v hx (Q.tiny ha hd hv hm) hs (Q.room ha hd hv hm)
  have H := hP H₀ le_rfl
  have hc := hy.corner q.range.1 (H.corner h hr hx)
  have hn : ∀ k, 0 < N k := fun k => (hy.ranks k).1
  obtain ⟨D,hD⟩ := q.series
  refine ⟨v,hv,hm,smooth_down h.hh hs,N,hy.increase,hy.ranks,
    joint_profile hl h hr hx hn hc,
    iterated_profile hl h hr hx (Q.near v hv hm).2 hD q.range.1 hn
      hy.increase.tendsto_atTop hc ?_⟩
  intro t ht
  exact ⟨_,hy.positive ht (H.along h hr hx (Ioo_subset_Icc_self ht) tendsto_id
    (Eventually.of_forall fun _ => ht) tendsto_const_nhds)⟩

end FoldExit.SmoothInput
