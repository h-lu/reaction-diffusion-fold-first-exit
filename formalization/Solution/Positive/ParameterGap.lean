module

public import Solution.Positive.PairGrowth

@[expose] public section

/-! # Comparison of polynomial trajectories up to the earlier stopping time -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Positive
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Packets
open FoldExit.Separation hiding mass
open FoldExit.Convolution FoldExit.LocalFlow FoldExit.Dual FoldExit.Leakage
open FoldExit.Tails MeasureTheory
variable {γ L A M T D : ℝ} {r₁ r₂ : Run} {u₀ v₀ : X} {U V f g₁ : ℝ → X}
  {P R Y Z : ℝ → ℝ} {J : Upper.Context h}
open FoldExit.Homogeneous
open FoldExit.Injection
variable {u' v' z z' ξ η : X} {u₁ v₁ : ℝ → X} {N₀ : ℕ} {τ : ℝ}
variable {D₀ : ℝ} {F₁ G₁ F₂ G₂ : ℝ → ℝ} {a₁ b₁ : ℝ → X} {y₀ : X}
open FoldExit.Impulse
open FoldExit.Deep FoldExit.SmoothInput
variable {σ : ℝ} {X₁ X₂ : ℝ → X}
variable {ys : ℕ → Input} {tr : ∀ i : ℕ, Kick.Trial p (e i) (τ/e i) w}
open FoldExit.Kick FoldExit.Recovery
variable {R₀ : ℝ} {ψ : Reaction}
open FoldExit.Regularize
variable {z₁ z₂ : ℝ → X}
variable {seqU : ℕ → ℝ → X}
open FoldExit.Sensitivity
variable {W : Sensitivity.Domain ip B m}
variable {lam : Option ℝ} {hl : 0 < p.L}
open FoldExit.Relaxation
variable {d₁ d₂ T₀ T₁ d₀ : ℝ} {a₀ b₀ : Input} {r₀ : Run}
  {Y₁ Y₂ F₀ G₀ : ℝ → Input} {A₀ A₁ : ℝ → Input →L[ℝ] Input}

def strength (ip : IncomingParams p) := max ip.L_F_e ip.L_G_e

lemma strength_pos (ip : IncomingParams p) : 0 < strength ip :=
  one_pos.trans_le (ip.hL_F_e_ge.trans (le_max_left _ _))

lemma field_lipschitz (ip : IncomingParams p) (he : ε ∈ Icc 0 ip.e_safe) (he' : ε ≤ 1)
    (hx : ‖x‖ < ip.R_inc) (hy : ‖y‖ < ip.R_inc) :
    ‖fields p ε x - fields p ε y‖ ≤ strength ip * ‖x-y‖ := by
  obtain ⟨hu,hv⟩ := max_lt_iff.mp hx
  obtain ⟨hu',hv'⟩ := max_lt_iff.mp hy
  have hf := ip.hF_lip 0 ε he _ _ _ _ hu hv hu' hv'
  have hg := ip.hG_lip 0 ε he _ _ _ _ hu hv hu' hv'
  rw [fields,fields,Prod.mk_sub_mk,Prod.norm_def,← smul_sub,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg he.1]
  exact max_le (hf.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg (x-y))))
    (((mul_le_of_le_one_left (norm_nonneg _) he').trans hg).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg (x-y))))

lemma field_parameter (hl : 0 < p.L) (hp : quadraticModel p) (ha : 0 < a)
    (y : Input) (ε : ℝ) :
    ‖fields p ε y-fields p a y‖ ≤ relative ε a * ‖fields p a y‖ := by
  have h₁ : F p 0 ε y.1 y.2 = F p 0 a y.1 y.2 := by rw [fast_field hl hp,fast_field hl hp]
  have h₂ : G p 0 ε y.1 y.2 = G p 0 a y.1 y.2 := by rw [slow_field hl hp,slow_field hl hp]
  rw [fields,fields,h₁,h₂,Prod.mk_sub_mk,Prod.norm_def,sub_self,norm_zero,max_eq_right (norm_nonneg _),
    ← sub_smul,norm_smul,Real.norm_eq_abs]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _) (relative_nn ε ha))
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha,relative,← mul_assoc,div_mul_cancel₀ _ ha.ne']

def pulled (p : Model) (x : Input) : Input := (down p x.1,down p x.2)

lemma pulled_gap (hh : 1 ≤ p.h) (x y : Input) : ‖pulled p x-pulled p y‖ ≤ ‖x-y‖ := by
  have h (u v : X) := Accuracy.projection_gap hh 0 u v
  simp only [proj_zero] at h
  exact max_le_max (h _ _) (h _ _)

def commonTime (r r' : Run) := min r.t r'.t

def baseCost (ip : IncomingParams p) (a T M ε : ℝ) (x y : Input) :=
  cost (strength ip) T M (‖x-y‖ + relative ε a * M) (relative ε a)

lemma run_size (h : Setup ip B m E b θ I) (hx : x ∈ ball p B) (he : ε ∈ Ioo 0 E)
    (ht : t ∈ Icc 0 (m.run 0 ε x).t) : ‖state (m.run 0 ε x) t‖ < ip.R_inc :=
  max_lt_iff.mpr ((h.H.entry 0 x hx ε he).small_fields t ht)

lemma base_gap (J : Upper.Context h) (hp : quadraticModel p)
    (hx : x ∈ ball p B) (hy : y ∈ ball p B) (he : ε ∈ Ioo 0 E) (ha : a ∈ Ioo 0 E)
    (hy₀ : ‖pulled p y‖ ≤ M)
    (hb : ∀ s ∈ Icc 0 (m.run 0 a y).t, ‖fields p a (state (m.run 0 a y) s)‖ ≤ M)
    (ht : t ∈ Icc 0 (commonTime (m.run 0 ε x) (m.run 0 a y))) :
    ‖state (m.run 0 ε x) t-state (m.run 0 a y) t‖ ≤ baseCost ip a (m.run 0 a y).t M ε x y := by
  have h₀ := ht.1.trans ht.2
  have hr := relative_nn ε ha.1
  have hu := (run_mild h hx he).shorten ⟨h₀,min_le_left _ _⟩
  have hv := (run_mild h hy ha).shorten ⟨h₀,min_le_right _ _⟩
  refine hu.stability hv (strength_pos ip) (by rw [sub_zero]; exact min_le_right _ _) hy₀
    (fun s hs => hb _ ⟨hs.1,hs.2.trans (min_le_right _ _)⟩)
    ((pulled_gap h.hh _ _).trans (le_add_of_nonneg_right
      (mul_nonneg hr ((norm_nonneg _).trans hy₀)))) ?_ ht
  intro s hs
  have hy' : s ∈ Icc 0 (m.run 0 a y).t := ⟨hs.1,hs.2.trans (min_le_right _ _)⟩
  have hx' := run_size h hx he (t:=s) ⟨hs.1,hs.2.trans (min_le_left _ _)⟩
  have hL := field_lipschitz ip ⟨he.1.le,(h.H.entry 0 x hx ε he).he.2.le.trans h.S.hsafe⟩ (he.2.trans J.unit).le hx'
    (run_size h hy ha hy')
  have hM := (field_parameter ip.rp.fc.fb.hL hp ha.1 _ ε).trans
    (mul_le_mul_of_nonneg_left (hb s hy') hr)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (fields p ε (state (m.run 0 a y) s)) _).trans
  rw [add_comm (‖x-y‖ + _)]
  exact add_le_add hL (hM.trans (le_add_of_nonneg_left (norm_nonneg _)))

end FoldExit.Positive
