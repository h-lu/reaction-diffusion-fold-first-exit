module

public import Solution.Incoming.OuterForcing

@[expose] public section

/-! # Uniqueness and norm estimate for the projected elliptic problem -/

noncomputable section
open Set
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {n : ℕ} {v f u y a b : X} {r : ℝ}

lemma projected_sub (ha : proj n a = a) (hb : proj n b = b) :
    proj n (a-b) = a-b := by
  rw [← projCLM_eq_proj,map_sub,projCLM_eq_proj,projCLM_eq_proj,ha,hb]

lemma lap_projected (hp : proj n y = y) (hl : lap p y f) : proj n f = f := by
  ext j
  rw [proj_apply]
  split
  · rfl
  next hj =>
    have h : y j = 0 := by rw [← hp,proj_apply,ite_eq_right hj]
    rw [hl j,h,mul_zero]

lemma lap_subtract (hu : lap p u a) (hy : lap p y b) : lap p (u-y) (a-b) := by
  intro j
  simp only [lp.coeFn_sub,Pi.sub_apply,hu j,hy j,mul_sub]

lemma coefficients_injective (p : Model) : Function.Injective (coefficients p) := by
  intro x y h
  ext j
  have hj := congrArg (fun z : X => z j) h
  change coefficients p x j = coefficients p y j at hj
  rw [coefficients_apply,coefficients_apply,coef,coef] at hj
  exact (div_left_inj₀ (Real.sqrt_pos.mpr (q_pos p j)).ne').mp hj

def lowerOp (ip : IncomingParams p) (n : ℕ) (v : X) :=
  fderiv ℝ (fun u => F p n 0 u v) ((buildChart ip.rp.fc n).lower v)

lemma RootField.trivial_kernel (h : RootField ip n v)
    (hr : 0 < r) (hr1 : r ≤ 1) (hH : r/4 ≤ (buildChart ip.rp.fc n).height v)
    (hp : proj n y = y) (hl : lap p y (-(lowerOp ip n v y))) : y = 0 := by
  have hc := h.coercivity hr hr1 hH hp hl
  change inner ℝ (coefficients p (-lowerOp ip n v y + lowerOp ip n v y)) (coefficients p y) ≤ _
    at hc
  rw [neg_add_cancel,map_zero,inner_zero_left,neg_mul,neg_nonneg] at hc
  have hpos := mul_pos (energyRate_pos ip.rp.fc.fb.hL) (Real.sqrt_pos.mpr hr)
  apply coefficients_injective p
  rw [map_zero]
  by_contra hy
  exact (mul_pos hpos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hy))).not_ge hc

lemma RootField.recover (h : RootField ip n v)
    (hr : 0 < r) (hr1 : r ≤ 1) (hH : r/4 ≤ (buildChart ip.rp.fc n).height v)
    (hp : proj n y = y) (hl : lap p y (f - lowerOp ip n v y)) :
    ‖y‖ ≤ invLinearBound ip.rp.fc / Real.sqrt r * ‖f‖ := by
  have hs := ip.hsafe_ball 0 ⟨le_rfl,ip.he_safe_pos.le⟩ _ _ h.graph h.small
  have hf : proj n f = f := by
    have hw := lap_projected hp hl
    rw [← projCLM_eq_proj,map_sub,projCLM_eq_proj,projCLM_eq_proj] at hw
    unfold lowerOp at hw
    rw [fderiv_F_u ip.rp.fc.fb.hL n hs,proj_idem] at hw
    exact sub_left_inj.mp hw
  obtain ⟨hp',hl'⟩ := solveLin_spec ip.rp.fc n h.lower ((by positivity : 0 < r/4).trans_le hH) hf
  have hsub := lap_subtract hl hl'
  change lap p (y-solveLin ip.rp.fc n v f)
    (f-lowerOp ip n v y - (f-lowerOp ip n v (solveLin ip.rp.fc n v f))) at hsub
  rw [sub_sub_sub_cancel_left,← neg_sub (lowerOp ip n v y) (lowerOp ip n v (solveLin ip.rp.fc n v f)),
    ← map_sub] at hsub
  rw [sub_eq_zero.mp (h.trivial_kernel hr hr1 hH (projected_sub hp hp') hsub)]
  exact solveLin_sqrt _ _ h.lower hr hr1 hH _

end FoldExit.Incoming
