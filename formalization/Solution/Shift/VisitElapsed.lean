module

public import Solution.Shift.StripVelocity

public section

/-! # Spatially regular increments of a single physical orbit -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Shift
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
open FoldExit.Tails FoldExit.LocalFlow FoldExit.Dual FoldExit.Recovery
open FoldExit.Transport MeasureTheory
variable {p : Model} {B : Box} {m : Family} {x y : Input}
  {i j k n : ℕ} {a t s c C K E b θ ε L A M T D γ σ δ Y R : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {J : Upper.Context h} {r q : Run}
  {u v w z u₀ v₀ u' v' : X} {U V f : ℝ → X}
open FoldExit.CoeffError FoldExit.SmoothGraph
variable {H : OperatorWindow ip}
open FoldExit.Span
variable {B₀ : Bounds h a}
variable {α β : ℝ → ℝ}
variable {F₀ W₀ D₀ Z : ℝ} {z₀ : Contact}
variable {d : FactorsX B₀}
open FoldExit.Crossing FoldExit.AiryPole FoldExit.AiryAsymp
variable {τ ρ : ℝ} {e g ξ χ : ℕ → ℝ} {qs : ℕ → Run}
variable {ι : Type} {l : Filter ι} {S : ℝ} {hs : τ < S}
variable {N : ι → ℕ} {uT : ι → ℝ}
open FoldExit.Sensitivity
variable {W : Sensitivity.Domain ip B m} {y₀ : ℝ × X}
open FoldExit.Phase
variable {hS : S ∈ Ioo τ (contact p 0 m x).T}
open FoldExit.RegularArc
variable {ρ' τ' : ℝ} {R₁ : Linearized W (down p x.2)}

lemma visit_interval (P : Visit h a ε r s) (Q : Visit h a ε r T) (ht : t ∈ Icc s T) :
    Visit h a ε r t :=
  ⟨P.data,P.param,⟨P.clock.1.trans ht.1,ht.2.trans Q.clock.2⟩,
    P.late.trans (mul_le_mul_of_nonneg_left ht.1 P.param.1.le)⟩

lemma regular_elapsed (h : Setup ip B m E b θ I) (ha : a ∈ Ioc (0:ℝ) 1) (j : ℕ) :
    ∃ K > (0:ℝ), ∀ {r ε s t}, Visit h a ε r s → Visit h a ε r t → s ≤ t →
      Sob p j (r.u t-r.u s) (K*(t-s)) ∧ Sob p j (r.v t-r.v s) (K*(ε*(t-s))) := by
  obtain ⟨C,hC,hb⟩ := positive_fields h.smooth ha (j+2)
  obtain ⟨L,hL,hf⟩ := h.W.region.source j
  refine ⟨C+L*(1+C),by positivity,?_⟩
  intro r ε s t P Q ht
  obtain ⟨x,hx,rfl⟩ := P.data
  let r := m.run 0 ε x
  have he := P.param.1
  obtain ⟨hu,hv⟩ := (h.H.entry 0 x hx ε P.param).stopped.mild Q.clock.2
  have hs := hb 0 _ hx _ P.param _ P.clock P.late
  have hi (u : ℝ) (hh : u ∈ Icc s t) :
      Fields p j (F p 0 ε (r.u u) (r.v u)) (G p 0 ε (r.u u) (r.v u)) (L*(1+C)) := by
    have hh' := visit_interval P Q hh
    have hr := actual_range h.H h.W.region h.heR hx P.param hh'.clock
    exact hf 0 hr.small hr.fast hr.slow ((hb 0 _ hx _ P.param _ hh'.clock hh'.late).drop
      (Nat.le_add_right _ _))
  constructor
  · simpa only [one_mul] using mild_elapsed (mild_restrict_right zero_le_one P.clock.1 ht hu)
      zero_le_one ht hs.fast (fun _ hh => (hi _ hh).fast)
  rw [show (C+L*(1+C))*(ε*(t-s)) = (ε*C+ε*(L*(1+C)))*(t-s) by ring]
  refine mild_elapsed (mild_restrict_right he.le P.clock.1 ht hv) he.le ht hs.slow ?_
  intro y hy
  simpa only [abs_of_pos he] using sob_smul (hi _ hy).slow ε

lemma reverse_sob (hu : Sob p j (u-v) C) : Sob p j (v-u) C := by
  simpa using sob_smul hu (-1)

lemma increments (h : Setup ip B m E b θ I) (ha : a ∈ Ioc (0:ℝ) 1) (j : ℕ) :
    ∃ K > (0:ℝ), ∀ {r ε s t}, Visit h a ε r s → Visit h a ε r t →
      Sob p j (r.u t-r.u s) (K*|t-s|) ∧ Sob p j (r.v t-r.v s) (K*(ε*|t-s|)) := by
  obtain ⟨K,hK,hb⟩ := regular_elapsed h ha j
  refine ⟨K,hK,?_⟩
  intro r ε s t P Q
  rcases le_total s t with ht|ht
  · rw [abs_of_nonneg (sub_nonneg.mpr ht)]
    exact hb P Q ht
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ht)]
  exact ⟨reverse_sob (hb Q P ht).1,reverse_sob (hb Q P ht).2⟩

end FoldExit.Shift
