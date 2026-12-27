module

public import Solution.Inner.CoefficientChoice

public section

/-! # Uniform expansion on the full ball and all smaller balls -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t θ M C d K : ℝ} {n : ℕ} {x : Input} {z : Contact} {r : Run} {v w : X}
variable {a b s Y : ℝ} {V : X} {A : OperatorWindow ip} {H : SpatialWindow ip}
open FoldExit.AiryPole FoldExit.AiryAsymp
variable {R σ L U P : ℝ} {ψ : X}
variable {T : ℝ}
variable {N : ℝ} {q : ScalarData} {g : Chart}
open MeasureTheory FoldExit.Outgoing
variable {k c l : ℝ} {f : ℝ → ℝ} {G₀ : ℝ → X}
variable {o : ℝ → ℝ} {Q : ℝ}
variable {Z : ℝ → ℝ → X} {fc : FoldChartParams p}
variable {m : Family} {E E' : ℝ} {y W : ℝ → X} {u : Exit} {F : PassageBox ip B m E}

variable {coeff : ℕ → Input → Exit}

theorem Prepared.expansion (h : Prepared F H A E' K C L R U P Y) (hh : 1 ≤ p.h) :
    ∃ coeff, expansion p B m standardAiry coeff E' ∧
      ∀ n, ∀ x ∈ ball p B, selected ip B m n x (coeff n x) := by
  classical
  have ht : ∀ n, ∀ x ∈ ball p B, ∃ u, selected ip B m n x u ∧
      atInput p B m E' (floorRate B.ρ) (Prepared.cost F H A K C L R U P Y) n x u :=
    fun n _ hx => h.choose hh n hx
  choose! coeff h₁ h₂ using ht
  have hd : 0 < Prepared.cost F H A K C L R U P Y :=
    (by norm_num : (0:ℝ)<3).trans_le ((le_max_right _ _).trans (le_max_left _ _))
  exact ⟨coeff,⟨_,floor_rate F.layer.window.hρ,_,hd,h₂⟩,h₁⟩

lemma subball {r' δ : ℝ} (hr : r' ≤ B.r) (hd : δ ≤ B.δ) :
    ball p ⟨B.b,B.ρ,r',δ⟩ ⊆ ball p B :=
  fun _ hx => ⟨hx.1,hx.2.1.trans hr,hx.2.2.trans hd⟩

lemma expansion_subball (he : expansion p B m standardAiry coeff E')
    {r' δ : ℝ} (hr : r' ≤ B.r) (hd : δ ≤ B.δ) :
    expansion p ⟨B.b,B.ρ,r',δ⟩ m standardAiry coeff E' := by
  obtain ⟨c,hc,C,hC,h⟩ := he
  exact ⟨c,hc,C,hC,fun n x hx => h n x (subball hr hd hx)⟩

theorem PassageBox.full (F : PassageBox ip B m E) (hh : 1 ≤ p.h)
    (H : SpatialWindow ip) (A : OperatorWindow ip) :
    ∃ E' ∈ Ioc 0 E, ∃ coeff,
      (∀ n, ∀ x ∈ ball p B, selected ip B m n x (coeff n x)) ∧
      ∀ r' ≤ B.r, ∀ δ ≤ B.δ,
        let B' : Box := ⟨B.b,B.ρ,r',δ⟩
        realizes p B' m E' ∧ tracking p B' m E' ∧ innerWindow p B' m standardAiry E' ∧
        expansion p B' m standardAiry coeff E' := by
  obtain ⟨E',_,_,_,_,_,_,_,h⟩ := F.prepare hh H A
  obtain ⟨coeff,he,hc⟩ := h.expansion hh
  refine ⟨E',h.interval,coeff,hc,?_⟩
  intro r' hr δ hd B'
  obtain ⟨h₁,h₂,h₃,_⟩ := F.on_subball hh H A h.interval h.crosses hr hd
  exact ⟨h₁,h₂,h₃,expansion_subball he hr hd⟩

end FoldExit.Inner
