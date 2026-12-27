module

public import Solution.Alignment.SmallPropagation
public import Solution.Estimate.LeadingLimit
public import Solution.CoeffError.LeadingEstimate
public import Solution.Inner.ExpansionFamily

public section

/-! # Exit comparison when the error dominates the inner scale -/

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

lemma bounded_history (P : Paths h l e σ) : history P P.stop (2*ip.R_inc) := by
  intro t ht
  have hi := (div_pos h.width.pos P.param.1).le.trans ht.1
  obtain ⟨hu,hv⟩ := P.first.small_fields t ⟨hi,(le_min_iff.mp ht.2).1⟩
  obtain ⟨hw,hy⟩ := P.second.small_fields t ⟨hi,(le_min_iff.mp ht.2).2⟩
  rw [two_mul,field_dist]
  exact ⟨(norm_sub_le _ _).trans (add_le_add hu.le hw.le),
    (norm_sub_le _ _).trans (add_le_add hv.le hy.le)⟩

lemma base_part (s t : Terms) : size (s.E0-t.E0) ≤ leading s t :=
  (le_add_of_nonneg_right (Estimate.nonneg _)).trans
    (le_add_of_nonneg_right (Estimate.nonneg _))

lemma wide_propagation (h : Setup ip B m E b θ I) (Q : PassageBox ip B m E)
    (G₀ : SpatialWindow ip) (H : OperatorWindow ip) (l : ℕ) (hξ : 0 < ξ) :
    ∃ K > (0:ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ {σ} (P : Paths h l e σ), ξ*η e^2 ≤ σ →
      size (actual P.n m e P.x-actual 0 m e P.x) ≤ K*σ := by
  obtain ⟨E',he,f,_,hf⟩ := Q.full h.hh G₀ H
  have ha : expansion p B m standardAiry f E' := (hf _ le_rfl _ le_rfl).2.2.2
  obtain ⟨C,hc,hb⟩ := Estimate.expansion_bound ha
  obtain ⟨K,hk,hs⟩ := low_order h Q.path H l standardAiry
  refine ⟨K+4*C/ξ,by positivity,?_⟩
  filter_upwards [Ioo_mem_nhdsGT he.1] with e he' σ P hx
  let F := fun n => terms p n B m standardAiry f P.x
  have h₀ : ∀ n, size (actual n m e P.x-(F n).E0) ≤ 2*C*η e^2 := by
    intro n
    obtain ⟨ho,hu⟩ := hb n P.x P.member.2
    exact Estimate.small_exit ⟨P.param.1,P.unit⟩ hc.le ho (hu e he')
  have hl := (base_part (F P.n) (F 0)).trans
    ((hs P.large P.nn P.tail P.x P.member P.near f).trans
      (mul_le_mul_of_nonneg_left P.reduced hk.le))
  have hu : size ((F 0).E0-actual 0 m e P.x) ≤ 2*C*η e^2 := by
    rw [← Estimate.neg,neg_sub]; exact h₀ 0
  have hd := (Estimate.dist_triangle _ (F P.n).E0 _).trans
    (add_le_add (h₀ P.n) ((Estimate.dist_triangle _ (F 0).E0 (actual 0 m e P.x)).trans
      (add_le_add hl hu)))
  have hh := mul_le_mul_of_nonneg_left ((le_div_iff₀' hξ).mpr hx) (by positivity : 0 ≤ 4*C)
  apply hd.trans
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

end FoldExit.Alignment
