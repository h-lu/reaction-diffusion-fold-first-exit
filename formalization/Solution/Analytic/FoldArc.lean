module

public import Solution.Analytic.ArcRoom

public section

/-! # Analytic estimates applied at a true double zero -/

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

lemma endpoint_positive (hf : FoldPoint fc n z) (hv : VelocityBounds fc M)
    (hb : chartOK p n (buildChart fc n) B) (hs : smallSection M B.ρ) (hp : 0 < B.ρ)
    (ha : |critical (buildChart fc n) z| ≤ B.ρ/4) :
    B.ρ^2/32 ≤ velocity fc.fb.hL fc.fb.gp n z.v B.ρ := by
  let a := critical (buildChart fc n) z
  have h : B.ρ/2 ≤ B.ρ-a := by unfold a; linarith only [hp,(abs_le.mp ha).2]
  have ht := (hf.lower hv hb ha hs (right_mem_Icc.mpr ((half_pos hp).le.trans h))).2
  rw [add_sub_cancel] at ht
  refine le_trans ?_ ht
  linarith only [pow_le_pow_left₀ (half_pos hp).le h 2]

theorem fold_jets (h : Size fc.fb.gp δ A C) (hv : VelocityBounds fc M)
    (hb : chartOK p 0 (buildChart fc 0) B) (hs : smallSection M B.ρ)
    (hp : 0 < B.ρ) (hd : B.ρ ≤ δ) (hr : 0 < r) (hD : 0 < D) :
    ∃ L > (0:ℝ), ∀ z, FoldPoint fc 0 z → |critical (buildChart fc 0) z| ≤ B.ρ/4 →
      3/8 ≤ ν p 0 (buildChart fc 0) z →
      strip r (budget fc.fb.gp δ) z.v → strip r D z.V → ∀ n,
      JetGap fc.fb.hL fc.fb.gp n z.v z.V (critical (buildChart fc 0) z) B.ρ
        (L*decay (r/8) n) := by
  have h₁ : B.ρ < fc.A_c := (le_max_left _ _).trans_lt hb.1
  have h₂ : B.ρ < fc.fb.gp.A_g :=
    (by linarith only [h₁,fc.hA_eq,fc.fb.hA₀_pos] : B.ρ < fc.fb.A₀).trans_le fc.fb.hA₀_le
  obtain ⟨K,hK,hc⟩ := extended_control fc.fb.hL fc.fb.gp
  obtain ⟨ε,he,he₁,he₂,he₃,he₄⟩ := room fc.fb.gp h.radius hp (zero_lt_one.trans_le hK) hD
  obtain ⟨L,hL,hg⟩ := arc_jets fc.fb.hL h he hr D
  refine ⟨L,hL,?_⟩
  intro z hf ha hn hu hw
  rw [ν,velocity_direction hf.inside] at hn
  exact hg (signed_patch (hc 0) hr.le hp ha hd h₂ he₁ he₂ he₃ he₄ hu hw
    hf.zero hn (endpoint_positive hf hv hb hs hp ha))

end FoldExit.Analytic
