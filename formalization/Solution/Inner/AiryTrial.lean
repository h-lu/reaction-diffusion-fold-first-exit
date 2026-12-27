module

public import Solution.Inner.UnshiftedClock

@[expose] public section

/-! # Differential identities for the Airy trial and the logarithmic time correction -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {p : Model} {n : ℕ} {s t e k ν₀ x M a b c m r h : ℝ} {z : Contact}
    {v V q w : X} {g : Chart}

lemma trial_deriv (z : Contact) (w q : X) (hk : 0 < k) (hν : 0 < ν₀) (he : 0 < e)
    (ht : indexAt z e t < delayOf k ν₀) :
    HasDerivAt (trialField k ν₀ e z w q)
      (z.V + (η e*wFun k ν₀ (indexAt z e t)) • q) t := by
  have hd := (hasDerivAt_id' t).sub_const z.T
  have hi := hd.div_const (η e ^ 2)
  have hl := (airyLog_deriv (e := e) hk hν ht).comp t hi
  have hp := eta_positive he
  have hf := ((hl.smul_const q).const_add w).const_smul e
  refine ((hd.smul_const z.V).add hf).congr_deriv ?_
  rw [one_smul,smul_smul]
  congr 2
  change e*(wFun k ν₀ (indexAt z e t)*(1/η e^2)) = _
  have hx : e*(1/η e^2) = η e := by
    field_simp
    exact (eta_cube he).symm
  rw [mul_left_comm,hx,mul_comm]

lemma trial_value (z : Contact) (w q : X) (he : 0 < e) (s : ℝ) :
    trialField k ν₀ e z w q (slowTime z e s) =
      (η e^2*s) • z.V + e • airyField k ν₀ e w q s := by
  rw [trialField,index_slowTime z he,slowTime,add_sub_cancel_left]

def timeLog (k ν₀ a : ℝ) := a/(2*k*ν₀)

def correction (k ν₀ c m a b h e s : ℝ) :=
  zFun k ν₀ c m a b h s - ell e * timeLog k ν₀ a * deriv (wFun k ν₀) s

def residual (k ν₀ c m a b h e s : ℝ) :=
  c * wFun k ν₀ s ^ 3 + s * wFun k ν₀ s * m +
    (b + airyLog k ν₀ e s * a) + h

lemma correction_deriv (hk : 0 < k) (hν : 0 < ν₀) (hs : s < delayOf k ν₀) :
    HasDerivAt (correction k ν₀ c m a b h e)
      (2*k*wFun k ν₀ s * correction k ν₀ c m a b h e s +
        residual k ν₀ c m a b h e s) s := by
  have h₁ := hasDerivAt_zFun (c := c) (mixed := m) (aPsi := a) (pval := b) (χ := h) hk hν hs
  have h₂ := (hasDerivAt_wFun_deriv hk hν hs).const_mul (ell e * timeLog k ν₀ a)
  refine (h₁.sub h₂).congr_deriv ?_
  unfold correction residual rFun airyLog timeLog
  field_simp
  ring

end FoldExit.Inner
