module

public import Solution.SmoothInput.LimitsOnSubboxes

@[expose] public section

/-! # Choosing the entrance box inside the domain of the reduced variation -/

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

def neighborhoods (B : Box) (E : ℝ) (P : Box → ℝ → Prop) :=
  ∃ r > (0:ℝ), ∃ δ > (0:ℝ), ∃ s ∈ Ioc 0 E, ∀ r' ∈ Ioc 0 r, ∀ δ' ∈ Ioc 0 δ,
    P ⟨B.b,B.ρ,r',δ'⟩ s

theorem from_domain (ha : admissible p) {P : Box → ℝ → Prop}
    (hc : ∀ {ip : IncomingParams p} {B : Box} {m : Family} {E b θ : ℝ} {I : Leakage.Branch}
      {h : Setup ip B m E b θ I}, Upper.Context h →
      ∀ W : Domain ip B m, B.δ < W.radius → neighborhoods B E P) :
    small p P := by
  obtain ⟨ip,A,G₀,R,hR,hw⟩ := regular_family ha
  obtain ⟨l,hl₀,h₀⟩ := Entry.regular_levels ha hw
  obtain ⟨d,hd,hD⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hl₀).mp (domains ip ha A)
  refine ⟨min (min l d) ip.R_inc,lt_min (lt_min hl₀ hd) ip.hR_inc_pos,?_⟩
  intro a ha' ρ hρ
  obtain ⟨hal,hi⟩ := lt_min_iff.mp ha'.2
  obtain ⟨hl₁,hd₁⟩ := lt_min_iff.mp hal
  obtain ⟨hs,hc',r,hr,δ,hδ,E,he,hf⟩ := h₀ a ⟨ha'.1,hl₁⟩
    ρ ⟨hρ.1,hρ.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  obtain ⟨hp,m,⟨Q⟩⟩ := hf r ⟨hr,le_rfl⟩ δ ⟨hδ,le_rfl⟩
  obtain ⟨W⟩ := hD (show a ∈ Ioo 0 d from ⟨ha'.1,hd₁⟩) rfl Q
  let δ' := min δ (W.radius/2)
  have hd' : 0 < δ' := lt_min hδ (half_pos W.pos)
  have hw' : δ' < W.radius := (min_le_right _ _).trans_lt (half_lt_self W.pos)
  let B : Box := ⟨a,ρ,r,δ'⟩
  have he' : min E R ∈ Ioc 0 E := ⟨lt_min he.1 hR.pos,min_le_left _ _⟩
  have he₁ := he'.2.trans_lt he.2
  let F : PassageBox ip B m (min E R) := Upper.restrictBox Q le_rfl (min_le_left _ _) he'
  let W' : Domain ip B m :=
    ⟨W.op,W.M,W.path,W.D,W.J,W.radius,W.pos,W.level,W.chart,W.eq,W.window⟩
  obtain ⟨I,hI⟩ := Leakage.choose_branch p B
  obtain ⟨b,θ,⟨h⟩⟩ := setup_exists ha F.layer.window hR he₁.le (min_le_right _ _)
    hr.le hd'.le hi hp hI
  let J : Upper.Context h := ⟨A,G₀,F,hp,hI,hr,hd',he₁,hi⟩
  obtain ⟨s,hs',t,ht',e,he₂,hy⟩ := hc J W' hw'
  exact ⟨hs,hc',s,hs',t,ht',e,⟨he₂.1,he₂.2.trans_lt he₁⟩,hy⟩

end FoldExit.SmoothInput
