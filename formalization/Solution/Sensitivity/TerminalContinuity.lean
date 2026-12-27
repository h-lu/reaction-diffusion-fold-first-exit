module

public import Solution.Sensitivity.OperatorLimit

public section

/-! # Limits of contact states and velocities on spatially bounded input sets -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Sensitivity
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation MeasureTheory
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family}
  {w w' v v' u u' y ξ η : X} {g : Chart} {z z' : Contact}
  {T S t s c b σ r δ d K L A C M E a ε : ℝ} {n j k : ℕ}
  {f f' U V Z : ℝ → X} {G : ℝ → X →L[ℝ] X} {D : LagBall ip}
  {ι : Type} {l : Filter ι}
variable {W : Domain ip B m}

lemma lap_small (hC : 0 < C) (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ {v y : X}, Sob p 4 v C → lap p v y → ‖v‖ < δ → ‖y‖ < ε := by
  let D := max 1 (4*C/ε)
  have hd : 1 ≤ D := le_max_left _ _
  have hp := one_pos.trans_le hd
  have hh : 4*C ≤ D*ε := (div_le_iff₀ he).mp (le_max_right _ _)
  refine ⟨C/D^4,by positivity,?_⟩
  intro v y hv hy hn
  have h := interpolate hn.le (hv.mono (by rw [div_mul_cancel₀ _ (by positivity : D^4 ≠ 0)]))
    hd (by decide : 0+2 ≤ 4)
  refine (lap_estimate h hy).norm.trans_lt ?_
  have h₁ : D ≤ D^2 := by nlinarith only [hd]
  have h₂ := hh.trans (mul_le_mul_of_nonneg_right h₁ he.le)
  norm_num
  field_simp
  nlinarith only [h₂,hC]

variable {x : ι → X}

lemma terminal_limit (hw : Member W w) (hx : Tendsto x l (𝓝 w))
    (hm : ∀ᶠ i in l, Member W (x i)) :
    Tendsto (fun i => (orbit m (x i)).v) l (𝓝 (orbit m w).v) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [hm,hx.eventually (small_cost w (terminalCost ip W.M) he)] with i hi hh
  rw [dist_eq_norm]
  exact (terminal_bound hi hw).trans_lt hh

lemma velocity_limit (hw : Member W w) (hx : Tendsto x l (𝓝 w))
    (hm : ∀ᶠ i in l, Member W (x i)) (hc : 0 < C) (hs : Sob p 4 (orbit m w).v C)
    (hb : ∀ᶠ i in l, Sob p 4 (orbit m (x i)).v C) :
    Tendsto (fun i => (orbit m (x i)).V) l (𝓝 (orbit m w).V) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have hh := half_pos he
  obtain ⟨δ,hδ,hd⟩ := lap_small (p:=p) (add_pos hc hc) hh
  have hp := slow_H_pos ip.rp
  have ht := terminal_limit hw hx hm
  filter_upwards [hm,hb,ht.eventually (Metric.ball_mem_nhds _ hδ),
    ht.eventually (Metric.ball_mem_nhds _ (pow_pos (div_pos hh hp) 2))] with i hi hf h₁ h₂
  rw [dist_eq_norm] at h₁ h₂ ⊢
  have h₃ := hd (sob_sub hf hs)
    (lap_subtract hi.red.2.2.2.2.2.2.1 hw.red.2.2.2.2.2.2.1) h₁
  have h₄ : ‖reaction ip (orbit m (x i)).v-reaction ip (orbit m w).v‖ ≤ ε/2 :=
    (hi.reaction_holder hw (right_mem_Icc.mpr hi.time.1.le)).trans
      ((le_div_iff₀' hp).mp (Real.sqrt_le_iff.mpr ⟨(div_pos hh hp).le,h₂.le⟩))
  have heq : (orbit m (x i)).V-(orbit m w).V =
      ((orbit m (x i)).V-reaction ip (orbit m (x i)).v-((orbit m w).V-reaction ip (orbit m w).v))+
      (reaction ip (orbit m (x i)).v-reaction ip (orbit m w).v) := by abel
  rw [heq]
  exact (norm_add_le _ _).trans_lt ((add_lt_add_of_lt_of_le h₃ h₄).trans_eq (add_halves ε))

end FoldExit.Sensitivity
