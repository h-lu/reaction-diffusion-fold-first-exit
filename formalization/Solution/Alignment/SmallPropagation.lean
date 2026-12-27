module

public import Solution.Alignment.ReturnToTime

@[expose] public section

/-! # Uniform comparison for errors below the inner scale -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Alignment
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.Recovery FoldExit.ReducedError FoldExit.CoeffError
variable {p : Model} {ip : IncomingParams p} {fc : FoldChartParams p} {gp : GraphParams p}
  {k i j n N l : ℕ} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E θ t s T e σ L D₀ : ℝ} {x : Input} {w y v u : X} {z z' : Contact}
  {r r' : Run} {h : Setup ip B m E b θ I} {H : OperatorWindow ip}
variable {Y : ℝ} {u' v' V W : X}
variable {D : LagBall ip} {S : StripData ip D B.b} {J : LagRates} {q₀ : ℝ}
variable {P : Transport.Paths h l e σ}
open FoldExit.Transport FoldExit.AiryPole FoldExit.AiryAsymp
variable {G₀ : SpatialWindow ip} {a U D₁ δ ξ τ : ℝ} {q : ScalarData} {g : Chart}
open FoldExit.Crossing
variable {u₀ v₀ f g₀ Z : X} {N₀ R₀ : ℝ}
variable {o : ℝ → ℝ} {s' t' : ℝ} {m₀ : ℕ}
variable {w₀ F₀ F₁ G₁ G₂ U₁ U₂ V₁ V₂ : X}
variable {γ A₀ : ℝ} {u₁ v₁ : ℝ → X} {z₀ : ℝ → ℝ}

def compareCost (p : Model) (K Y L δ : ℝ) :=
  max (hitCost p K Y L δ) (max K (max (32*Y*K+K) ((1+Y)*midCost p K Y L)))

lemma Prepared.compare (q : Prepared P δ K Y L) (hk : 0 < K) (hd : 0 < δ) :
    size (actual P.n m e P.x-actual 0 m e P.x) ≤ compareCost p K Y L δ*σ ∧
    history P P.stop (compareCost p K Y L δ*(σ/e)) := by
  obtain ⟨T,o,j⟩ := q.start
  have hl := div_pos P.pos P.param.1
  refine ⟨(j.hit hk hd).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) P.pos.le),?_⟩
  intro t ht
  by_cases h₁ : t ≤ joinAt P δ
  · exact (q.past t ⟨ht.1,h₁⟩).mono
      ((mul_le_mul_of_nonneg_left (scale_shift P).2 hk.le).trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hl.le))
  by_cases h₂ : t ≤ T
  · exact (j.before q.toSwitch hk ⟨le_of_not_ge h₁,h₂⟩ ht.2).mono
      (mul_le_mul_of_nonneg_right (((le_max_left _ _).trans (le_max_right _ _)).trans
        (le_max_right _ _)) hl.le)
  exact (j.after hk ⟨le_of_not_ge h₂,ht.2⟩).mono
    (mul_le_mul_of_nonneg_right (((le_max_right _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)) hl.le)

theorem small_propagation (h : Setup ip B m E b θ I) (Q : PassageBox ip B m E)
    (G₀ : SpatialWindow ip) (H : OperatorWindow ip) (l : ℕ) :
    ∃ b₁ ∈ Ioc (0:ℝ) 1, ∃ C > (0:ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ),
      ∀ {σ} (P : Paths h l e σ), σ ≤ b₁*η e^2 →
        size (actual P.n m e P.x-actual 0 m e P.x) ≤ C*σ ∧ history P P.stop (C*(σ/e)) := by
  obtain ⟨δ,hδ,K,hk,b₀,hb,hr⟩ := switch_family h Q G₀ H l
  obtain ⟨Y,hy,hm⟩ := motions h H
  obtain ⟨L,hl,hl',hs⟩ := source_family h H l
  let b₁ := min b₀ (δ/8/(16*K))
  have hb₁ : b₁ ≤ 1 := (min_le_left _ _).trans hb.2
  have hh : 16*K*b₁ ≤ δ/8 := (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  refine ⟨b₁,⟨lt_min hb.1 (by have := hδ.1; positivity),hb₁⟩,compareCost p K Y L δ,
    (hitCost_pos ip.rp.fc.fb.hL hk hy hl hδ.1).trans_le (le_max_left _ _),?_⟩
  filter_upwards [hr,hm,hs] with e hr' hm' hs' σ P ha
  have q := hr' P (ha.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)))
  have hi := (div_pos h.width.pos P.param.1).le.trans q.since
  have hv := hm' P.param
  have h₁ := P.first.stopped.mild le_rfl
  have h₂ := P.second.stopped.mild le_rfl
  apply Prepared.compare (Y := Y) (L := L) _ hk hδ.1
  refine ⟨q,⟨q.finite,P.param.1,hy,h₁.1.2.1.mono (Icc_subset_Icc hi le_rfl),
    h₁.2.2.1.mono (Icc_subset_Icc hi le_rfl),hv _ P.x P.member.2 _ q.since _ q.finite⟩,
    ⟨q.full,P.param.1,hy,h₂.1.2.1.mono (Icc_subset_Icc hi le_rfl),
    h₂.2.2.1.mono (Icc_subset_Icc hi le_rfl),hv _ P.x P.member.2 _ q.since _ q.full⟩,
    hs' P ?_,hl,hl',?_⟩
  · have hc := ha.trans (mul_le_of_le_one_left (sq_nonneg _) hb₁)
    refine (pow_le_pow_left₀ P.pos.le hc 2).trans ?_
    rw [← pow_mul]
    exact (pow_le_pow_of_le_one (eta_positive P.param.1).le (eta_unit P)
      (by decide : 3 ≤ 2*2)).trans_eq (eta_cube P.param.1)
  exact (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 16*K)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hh (sq_nonneg _))

end FoldExit.Alignment
