module

public import Solution.SmoothInput.DifferentRanks

public section

/-! # A Gronwall bound with a spectral defect in both source terms -/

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

lemma rank_flow (hu : Entry S J₁ q₀ n ε x Z r₁)
    (hv : Entry S J₁ q₀ 0 ε x Z' r₂) (he : ε ≤ 1)
    (htail : ∀ t ∈ Icc 0 r₂.t, FourTails p n 0 0 r₂ ε t C)
    (ht : t ∈ Icc 0 (min r₁.t r₂.t)) :
    distance r₁ r₂ t ≤ amplification ip B.b ε * (2*C) := by
  let T := min r₁.t r₂.t
  have hT : 0 ≤ T := le_min hu.stopped.pos.le hv.stopped.pos.le
  have ht₀ := htail 0 (left_mem_Icc.mpr hv.stopped.pos.le)
  have hc := ht₀.fast.nn
  obtain ⟨hf,hg⟩ := hu.stopped.mild (min_le_left r₁.t r₂.t)
  obtain ⟨hf',hg'⟩ := hv.stopped.mild (min_le_right r₁.t r₂.t)
  obtain ⟨hu₀,hv₀⟩ := initial_gap hv ht₀
  let d := fun t => distance r₁ r₂ t + C
  have hd : ContinuousOn d (Icc 0 T) :=
    ((hf.2.1.sub hf'.2.1).prodMk (hg.2.1.sub hg'.2.1)).norm.add continuousOn_const
  have hb := fun s (hs : s ∈ Icc 0 T) => rank_forcing hu hv he
    ⟨hs.1,hs.2.trans (min_le_left _ _)⟩ ⟨hs.1,hs.2.trans (min_le_right _ _)⟩
    (htail _ ⟨hs.1,hs.2.trans (min_le_right _ _)⟩)
  have ha : ∀ s ∈ Icc 0 T, d s ≤ 2*C+(∫ _ in (0:ℝ)..s, (0:ℝ))+
      lipschitz ip ε * ∫ t in (0:ℝ)..s, d t := by
    intro s hs
    have hx : distance r₁ r₂ s ≤ C+lipschitz ip ε * ∫ t in (0:ℝ)..s, d t :=
      max_le (mild_gap hs zero_le_one hd hf hf' hu₀ (fun i hi => (hb i hi).1))
        (mild_gap hs hu.he.1.le hd hg hg' hv₀ (fun i hi => (hb i hi).2))
    rw [intervalIntegral.integral_zero,add_zero]
    exact (add_le_add hx (le_refl C)).trans_eq (by ring)
  have hy := gronwall_forcing_exp hT (lip_pos ip ε) hd continuousOn_const ha t ht
  simp only [mul_zero,intervalIntegral.integral_zero,add_zero,sub_zero] at hy
  have hw : t ≤ 2*B.b/ε := (le_div_iff₀' hu.he.1).mpr
    ((mul_le_mul_of_nonneg_left (ht.2.trans (min_le_left _ _)) hu.he.1.le).trans hu.stopped.time)
  exact (le_add_of_nonneg_right hc).trans (hy.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw (lip_pos _ _).le)) (by positivity)))

lemma rank_end (J : Upper.Context h) (he : ε ∈ Ioo 0 E) (hy : 0 < Y)
    (hd : control h ε Y) (hx : x ∈ ball p B)
    (hg : let r := m.run n ε x; let r' := m.run 0 ε x
          distance r r' (min r.t r'.t) ≤ C) (hc : C < rise B.ρ) :
    ‖actual 0 m ε x-actual n m ε x‖ ≤ C+(1+Y)*(C/rise B.ρ) := by
  let r := m.run n ε x
  let r' := m.run 0 ε x
  have h₁ := h.H.entry n x hx ε he
  have h₂ := h.H.entry 0 x hx ε he
  have hu := hd.2 n _ hx
  have hv := hd.2 0 _ hx
  have hp := rise_pos h.H.hρ
  have ht := earlier_mean (B:=B) (hd.1 n _ hx) (hd.1 0 _ hx)
    h₁.stopped.pos h₂.stopped.pos hu.1 hv.1
  dsimp only at ht hg
  have ht' : rise B.ρ * min 1 |r.t-r'.t| ≤ C := by
    rw [← show avg (r.u (min r.t r'.t)-r'.u (min r.t r'.t)) =
      avg (r.u (min r.t r'.t))-avg (r'.u (min r.t r'.t)) from map_sub avgCLM _ _] at ht
    exact ht.trans ((mean_le _).trans ((le_max_left _ _).trans hg))
  rw [← le_div_iff₀' hp] at ht'
  have hl := (min_le_iff.mp ht').resolve_left (not_le.mpr ((div_lt_one hp).mpr hc))
  rw [norm_sub_rev,← dist_eq_norm]
  exact (exit_gap hu.2 hv.2 hg ⟨he.1,(he.2.trans J.unit).le⟩ hy).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hl (by positivity)))

end FoldExit.SmoothInput
