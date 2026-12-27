module

public import Solution.Inner.Prepared

@[expose] public section

/-! # One choice of coefficient for every parameter in the common interval -/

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

def selected (ip : IncomingParams p) (B : Box) (m : Family) (n : ℕ) (x : Input) (u : Exit) :=
  let z := contact p n m x
  let g := buildChart ip.rp.fc n
  ∃ y W w T K Z, FirstCorrection ip m n x y W w ∧
    (ScalarData.ofContact ip.rp.fc n z w).bounded K ∧
    (ScalarData.ofContact ip.rp.fc n z w).poleLimit T ∧ u = exitThird p n g z B w T Z

def atInput (p : Model) (B : Box) (m : Family) (E' c C : ℝ) (n : ℕ) (x : Input) (u : Exit) :=
  let z := contact p n m x
  let g := m.graph n
  let t := exitTerms p n g z B u
  κ p n g z ∈ Icc c C ∧ ν p n g z ∈ Icc c C ∧
    third p n g z B standardAiry x u ∧ t.bound ≤ C ∧
    ∀ e ∈ Ioo 0 E',
      let r := m.run n e x
      (∃ v ≥ c, HasDerivAt (fun s => avg (r.u s)) v r.t) ∧
      size (r.exit e-t.approx e) ≤ C*e^(17/16:ℝ)

def floorRate (ρ : ℝ) := min (1/4) (ρ^2/64)

lemma floor_rate (hρ : 0 < B.ρ) : 0 < floorRate B.ρ := by
  unfold floorRate
  positivity

def Prepared.cost (F : PassageBox ip B m E) (H : SpatialWindow ip) (A : OperatorWindow ip)
    (K C L R U P Y : ℝ) :=
  max (max K 3) (max (termsSize A B.b B.ρ F.M U K C L R F.C P (starFactor F.layer A F.M))
    (exitError F.layer.S F.layer.J B.ρ F.M U K C L F.C P Y H A))

theorem Prepared.choose (h : Prepared F H A E' K C L R U P Y)
    (hh : 1 ≤ p.h) (n : ℕ) (hx : x ∈ ball p B) :
    ∃ u, selected ip B m n x u ∧ atInput p B m E' (floorRate B.ρ)
      (Prepared.cost F H A K C L R U P Y) n x u := by
  let z := contact p n m x
  let g := buildChart ip.rp.fc n
  let d := Prepared.cost F H A K C L R U P Y
  obtain ⟨y,W,w,hc,hw⟩ := F.layer.correction n hx
  have hs := (contact_simple F.layer n hh hx).2
  rw [F.layer.window.graph] at hw hs
  have hf := h.bounds n x hx y W w hc
  have f := (hf (E'/2) ⟨half_pos h.interval.1,half_lt_self h.interval.1⟩).1
  have hb := f.estimates.coeff
  obtain ⟨T,ht⟩ := pole_limit hb
  obtain ⟨o,Z,hZ⟩ := f.response hs
  refine ⟨exitThird p n g z B w T Z,⟨y,W,w,T,K,Z,hc,hb,ht,rfl⟩,?_⟩
  unfold atInput
  rw [F.layer.window.graph]
  have hl : floorRate B.ρ ≤ 1/4 := min_le_left _ _
  have hu : max K 3 ≤ d := le_max_left _ _
  refine ⟨⟨hl.trans hb.fold.1,hb.fold.2.trans ((le_max_left _ _).trans hu)⟩,
    ⟨hl.trans ((by norm_num : (1:ℝ)/4 ≤ 3/8).trans hb.drift.1),
      hb.drift.2.trans ((le_max_right _ _).trans hu)⟩,
    f.third h.remainder ht hZ hw,?_,?_⟩
  · exact (f.terms_size h.remainder ht (hc.star_size F.layer A hh hx F.path) hZ).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  intro e he r
  obtain ⟨f',h₁,h₂⟩ := hf e he
  obtain ⟨v,hv,hd⟩ := f'.transverse
  exact ⟨⟨v,(min_le_right _ _).trans hv,hd⟩,
    (f'.residual h.remainder ht h₁ hZ h₂).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (Real.rpow_nonneg he.1.le _))⟩

end FoldExit.Inner
