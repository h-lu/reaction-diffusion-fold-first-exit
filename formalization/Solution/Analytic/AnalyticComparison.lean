module

public import Solution.Analytic.ExponentialRate

public section

/-! # Proposition 2.5 for analytic fast reaction and zero reduced feedback -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Analytic
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E θ t s T L c r δ σ d D ε a : ℝ} {x : Input} {z z' : Contact}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
variable {Y Y' W : ℝ × X} {F₀ : ℝ × X → ℝ} {ρ : ℝ}
open FoldExit.CoeffError
open FoldExit.AiryAsymp
variable {E' : ℝ} {f : ℕ → Input → Exit}

lemma center_near (hb : b ∈ Ioo 0 ((R/2)^2)) (hr : 0 < R)
    (hc : center p b ∈ Ioo (-(2*Real.sqrt b)) (-(Real.sqrt b/2))) : |center p b| < R := by
  have hh := (Real.sqrt_lt (hb.1.le) (by positivity : 0 ≤ R/2)).mpr hb.2
  exact abs_lt.mpr ⟨by linarith only [hc.1,hh],by linarith only [hc.2,Real.sqrt_nonneg b,hr]⟩

theorem analytic_comparison (ha : admissible p) (hx : analyticZero p) :
    small p (comparison p) := by
  obtain ⟨ip,A,G₀,R,hR,hz,hi,hw⟩ := zero_family ha hx
  obtain ⟨l,hl,h⟩ := FoldExit.Entry.regular_levels ha hw
  obtain ⟨d,M,C,hs⟩ := choose_size ha hx ip.rp.fc.fb.gp
  have hr := ip.hR_inc_pos
  have hd := hs.radius
  let a := budget ip.rp.fc.fb.gp d / 2
  have ha' : 0 < a := half_pos (budget_pos _ hd)
  refine ⟨min l (min ip.R_inc (min ((ip.R_inc/2)^2) (min d a))),by positivity,?_⟩
  intro b hb ρ hρ
  obtain ⟨hb₁,hb₂,hb₃,_,hb₅⟩ := show b < l ∧ b < ip.R_inc ∧ b < (ip.R_inc/2)^2 ∧ b < d ∧ b < a by
    simpa only [lt_min_iff] using hb.2
  obtain ⟨hρ₁,_,_,hρ₄,_⟩ := show ρ < l ∧ ρ < ip.R_inc ∧ ρ < (ip.R_inc/2)^2 ∧ ρ < d ∧ ρ < a by
    simpa only [lt_min_iff] using hρ.2
  obtain ⟨hs₀,hc,r,hr',δ,hδ,E,he,hf⟩ := h b ⟨hb.1,hb₁⟩ ρ ⟨hρ.1,hρ₁⟩
  refine ⟨hs₀,hc,?_⟩
  let δ' := min δ (min 1 a)
  have hd' : 0 < δ' := lt_min hδ (lt_min one_pos ha')
  obtain ⟨hp,m,⟨Q⟩⟩ := hf r ⟨hr',le_rfl⟩ δ' ⟨hd',min_le_left _ _⟩
  let B : Box := ⟨b,ρ,r,δ'⟩
  have he' : min E R ∈ Ioc 0 E := ⟨lt_min he.1 hR.pos,min_le_left _ _⟩
  have he₁ := he'.2.trans_lt he.2
  let F : PassageBox ip B m (min E R) := Upper.restrictBox Q le_rfl le_rfl he'
  obtain ⟨I,hI⟩ := Leakage.choose_branch p B
  obtain ⟨b',θ,⟨H⟩⟩ := setup_exists ha F.layer.window hR he₁.le (min_le_right _ _)
    hr'.le hd'.le hb₂ hp hI
  have hy := hi B (center_near ⟨hb.1,hb₃⟩ hr hc) ((abs_of_pos hb.1).trans_lt hb₂)
  have ht : δ' ≤ min 1 a := min_le_right _ _
  have hroom : b+δ' ≤ budget ip.rp.fc.fb.gp d :=
    (add_le_add hb₅.le (ht.trans (min_le_right _ _))).trans_eq (add_halves _)
  let W : Window H := ⟨⟨A,G₀,F,hp,hI,hr',hd',he₁,hb₂⟩,hz,hI.symm.trans hy,d,M,C,
    hs,hρ₄.le,ht.trans (min_le_left _ _),hroom⟩
  exact W.compare

end FoldExit.Analytic
