module

public import Solution.Analytic.ArcSigns

@[expose] public section

/-! # A uniform interval to test the negative slow direction -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Analytic
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
variable {p : Model} {n k j l : ℕ} {r t s a b c R M A C L K : ℝ} {u v w y : X}
variable {g : Chart} {gp : GraphParams p} {fc : FoldChartParams p} {B : Box}
  {α β D Y : ℝ} {f d : ℝ → X} {o : ℝ → ℝ}
variable {hL : 0 < p.L}
variable {δ m : ℝ}
open FoldExit.Inner FoldExit.SmoothGraph
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {F₀ : ℕ → ℝ × X → H} {x y' : ℝ × X} {z : Contact} {ε ρ : ℝ}

def budget (gp : GraphParams p) (δ : ℝ) := min δ gp.V_g / 4

lemma budget_pos (gp : GraphParams p) (hd : 0 < δ) : 0 < budget gp δ :=
  div_pos (lt_min hd gp.hV_pos) (by norm_num)

lemma shifted_strip (hr : 0 ≤ r) (hd : 0 < δ) (hv : strip r (budget gp δ) v)
    (hw : strip r D w) (hs : 0 ≤ s) (hu : s*D ≤ budget gp δ) :
    strip r δ (v+s • (-w)) ∧ ‖v+s • (-w)‖ < gp.V_g := by
  have hb : strip r (budget gp δ+budget gp δ) (v+s • (-w)) := by
    intro t ht
    rw [map_add,map_smul,map_neg]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_of_nonneg hs,norm_neg]
    exact add_le_add (hv t ht) ((mul_le_mul_of_nonneg_left (hw t ht) hs).trans hu)
  have hh : budget gp δ+budget gp δ < min δ gp.V_g := by
    unfold budget
    linarith only [lt_min hd gp.hV_pos]
  exact ⟨fun t ht => (hb t ht).trans (hh.le.trans (min_le_left _ _)),
    (hb.norm hr).trans_lt (hh.trans_le (min_le_right _ _))⟩

lemma room (gp : GraphParams p) (hd : 0 < δ) (hρ : 0 < ρ) (hc : 0 < C) (hD : 0 < D) :
    ∃ ε > (0:ℝ), ε ≤ ρ/2 ∧ ε*D ≤ budget gp δ ∧
      C*D^2*ε ≤ 3/8 ∧ C*(ε*D) ≤ ρ^2/32 := by
  let a := min (ρ/2) (budget gp δ/D)
  let b := min (3/8/(C*D^2)) (ρ^2/32/(C*D))
  have hp := budget_pos gp hd
  refine ⟨min a b,by unfold a b; positivity,(min_le_left _ _).trans (min_le_left _ _),
    (le_div_iff₀ hD).mp ((min_le_left _ _).trans (min_le_right _ _)),
    (le_div_iff₀' (by positivity)).mp ((min_le_right _ _).trans (min_le_left _ _)),?_⟩
  rw [mul_comm (min a b),← mul_assoc]
  exact (le_div_iff₀' (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))

lemma signed_patch (h : ∀ y ∈ histSet gp, JetBound 4 (extended hL gp 0) y C)
    (hr : 0 ≤ r) (hρ : 0 < ρ) (ha : |α| ≤ ρ/4) (had : ρ ≤ δ) (hg : ρ < gp.A_g)
    (hε : ε ≤ ρ/2) (hb : ε*D ≤ budget gp δ) (hc : C*D^2*ε ≤ 3/8)
    (hk : C*(ε*D) ≤ ρ^2/32) (hv : strip r (budget gp δ) v) (hw : strip r D w)
    (hz : velocity hL gp 0 v α = 0)
    (hj : 3/8 ≤ fderiv ℝ (extended hL gp 0) (α,v) (0,w))
    (hp : ρ^2/32 ≤ velocity hL gp 0 v ρ) :
    Patch hL gp v w α ρ r δ ε D := by
  have hi : α ≤ ρ := by linarith only [hρ,(abs_le.mp ha).2]
  have hm (a : ℝ) (ha' : a ∈ Icc α ρ) : |a| ≤ ρ :=
    abs_le.mpr ⟨by linarith only [ha'.1,hρ,(abs_le.mp ha).1],ha'.2⟩
  have hD := (norm_nonneg _).trans (hw.norm hr)
  have hy := (shifted_strip hr (hρ.trans_le had) hv hw le_rfl
    (by simpa using (budget_pos gp (hρ.trans_le had)).le : 0*D ≤ budget gp δ)).2
  simp only [zero_smul,add_zero] at hy
  have hv' (a : ℝ) (ht : a ∈ Icc α ρ) : (a,v) ∈ Inner.domain gp :=
    domain_iff.mpr ⟨(hm _ ht).trans_lt hg,hy⟩
  have h₀ := hv' α (left_mem_Icc.mpr hi)
  have h₁ := hv' ρ (right_mem_Icc.mpr hi)
  have hC := zero_le_one.trans (h _ (domain_hist h₀)).one
  refine ⟨by linarith only [hε,hρ,(abs_le.mp ha).2],hw.norm hr,?_⟩
  intro s hs
  have hl := mul_le_mul_of_nonneg_right hs.2 hD
  obtain ⟨ht,hu⟩ := shifted_strip hr (hρ.trans_le had) hv hw hs.1 (hl.trans hb)
  refine ⟨⟨hu,hi,fun a hh => (hm a hh).trans_lt hg,?_,?_⟩,hr,
    fun a hh => (hm a hh).trans had,ht⟩
  · exact left_sign h h₀ (domain_iff.mpr ⟨(domain_iff.mp h₀).1,hu⟩) (hw.norm hr) hs.1
      ((mul_le_mul_of_nonneg_left hs.2 (mul_nonneg hC (sq_nonneg _))).trans hc) hz hj
  exact right_sign h h₁ (domain_iff.mpr ⟨(domain_iff.mp h₁).1,hu⟩) (hw.norm hr) hs.1
    ((mul_le_mul_of_nonneg_left hl hC).trans (hk.trans hp))

end FoldExit.Analytic
