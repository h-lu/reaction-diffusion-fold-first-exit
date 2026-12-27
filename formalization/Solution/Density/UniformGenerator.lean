module

public import Solution.Density.HighOrderWindow

public section

/-! # Negative Sobolev bounds on a common time interval -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.Density

set_option autoImplicit false
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry FoldExit.Incoming
open FoldExit.Observation FoldExit.Estimate FoldExit.Regularity FoldExit.Smoothing
open FoldExit.ReducedError FoldExit.Tails FoldExit.LocalFlow FoldExit.Leakage FoldExit.Sensitivity FoldExit.Kernel
open FoldExit.Coupling FoldExit.Background FoldExit.Principal FoldExit.Detection

variable {p : Model} {B D : Box} {m : Family} {x y : Input} {k n j d i : ℕ}
  {a t s c C K E b θ ε L A M T γ σ δ τ α : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {W : Sensitivity.Domain ip B m} {hl : 0 < p.L}
  {u v w z : X} {ys : ℕ → Input} {ts ss : ℕ → ℝ}
  {φ ψ : Reaction} {lam : Option ℝ} {fast : Bool} {Z Y : X →L[ℝ] X}


open FoldExit.Dual FoldExit.Stationary
variable {G : ℝ → X →L[ℝ] X} {U V f g : ℝ → X}
  {P : Evolution p T K G} {H : Correction.Patch h}

open FoldExit.Convolution FoldExit.Correction

lemma near_multiplier (h : Setup ip B m E b θ I) (hf : regularOn φ h.R)
    (k : ℕ) (hδ : 0 < δ) :
    ∃ L > (0:ℝ), ∀ {u v}, Range p h.R ip.R_inc 0 u v →
      nearCenter p B.b k u v δ → controls p k (react p φ 0 u v) L := by
  obtain ⟨M,hm,hb⟩ := tame_reaction ip.rp.fc.fb.hL hf k ip.hR_inc_pos.le h.W.region.cover
  have hp := one_pos.trans_le hm
  have hc := cost_pos p k
  have ha : 0 < fieldBound p B δ :=
    add_pos_of_pos_of_nonneg hδ ((abs_nonneg _).trans (le_max_right _ _))
  refine ⟨cost p k*(M*(1+fieldBound p B δ)),by positivity,?_⟩
  intro u v hr hz
  have hu := sob_add hz.fast (sob_flat p _ (center p B.b))
  have hv := sob_add hz.slow (sob_flat p _ B.b)
  rw [sub_add_cancel] at hu hv
  apply controls.of_sob
  exact hb hr.small hr.fast hr.slow (hu.mono (add_le_add le_rfl (le_max_left _ _)))
    (hv.mono (add_le_add le_rfl (le_max_right _ _)))

lemma uniform_generator (J : Upper.Context h) (hw : B.δ < W.radius)
    (k : ℕ) (hA : 0 ≤ A) :
    ∃ a ∈ Ioc (0:ℝ) 1, ∃ L > (0:ℝ), ∀ {x}, x ∈ ball p B → tiny p B.b a x →
      Smoothing.atInput p (k+2) x A →
      a < (orbit m (down p x.2)).T ∧
      early p (k+2) a L (coefficient ip (orbit m (down p x.2))) := by
  have hR := h.W.region
  have h₀ := center_range h.H hR h.hh J.fast.le J.slow.le
  have hp := h.W.slope
  have hc := cost_pos p k
  obtain ⟨δ,hδ,hs⟩ := center_continuity ip.rp.fc.fb.hL (hR.fast.partial (1,0,0)) h₀ k
    (show 0 < Correction.damping p B/4/cost p k from div_pos (div_pos hp (by norm_num)) hc)
  obtain ⟨a,ha,ht,hz⟩ := short_fields J k hA hδ
  obtain ⟨D,hD,hf⟩ := near_multiplier h (hR.fast.partial (0,1,0)) k hδ
  obtain ⟨C,hC,hu⟩ := near_multiplier h (hR.slow.partial (1,0,0)) k hδ
  obtain ⟨L,hL,hv⟩ := near_multiplier h (hR.slow.partial (0,1,0)) k hδ
  refine ⟨a,⟨ha,by linarith only [ht,h.H.hb.2,ip.rp.hb_max_one]⟩,
    C*(2/dissipation p B.b*D)+L,by positivity,?_⟩
  intro x hx hy hin
  have hr := input_red h.H 0 hx
  have hT : a < (contact p 0 m x).T := by linarith only [ht,hr.lo,h.H.hb.1]
  refine ⟨hT,early_of_pos (ball_member h.hh hw hx).generator ⟨ha,hT⟩ ?_⟩
  intro t ht j hj w
  have ht' : t ∈ Ico 0 (contact p 0 m x).T := ⟨ht.1.le,ht.2.trans_lt hT⟩
  have hrt : AtRoot ip 0 ((contact p 0 m x).path t) :=
    ⟨hr.field t (Ico_subset_Icc_self ht'),hr.red.2.2.2.2.1 t ht'⟩
  have hh := FirstVariation.root_range hR hrt.toRootField
  have hn := hz hx hy hin t ht
  have hd := hs hh (by rw [abs_zero]; exact hδ.le) hn
  refine reduced_bound W hrt hR hp hj ?_ (hf hh hn) (hu hh hn) (hv hh hn) hC.le w
  rw [show -dissipation p B.b = dx p.f (center p B.b,B.b,0) by unfold dissipation; ring]
  exact (controls.of_sob hd).mono (by unfold Correction.damping; field_simp; exact le_rfl)

end FoldExit.Density
