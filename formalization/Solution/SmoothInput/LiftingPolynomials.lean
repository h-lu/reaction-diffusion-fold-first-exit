module

public import Solution.SmoothInput.SobolevTower

@[expose] public section

/-! # Spectral lifts of polynomials and two-mode perturbations -/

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

def lift (p : Model) (v : X) (k : ℕ) := bundle fun j => Real.sqrt (q p j ^ k) * v j

lemma lift_apply (hv : smooth p v) (k j : ℕ) :
    lift p v k j = Real.sqrt (q p j ^ k) * v j := by
  apply bundle_apply_of_mem
  rw [memℓp_two_iff_summable]
  exact (hv k).congr fun i => by rw [mul_pow,Real.sq_sqrt (pow_nonneg (q_pos _ _).le _)]

lemma lift_base (p : Model) (v : X) : lift p v 0 = v := by
  ext j
  unfold lift
  simp only [pow_zero,Real.sqrt_one,one_mul]
  exact bundle_apply_of_mem (lp.memℓp v) j

lemma lift_mem (hv : smooth p v) (hm : avg v = b) : lift p v ∈ space p b := by
  refine ⟨(congrArg avg (lift_base _ _)).trans hm,fun k j => ?_⟩
  rw [lift_base,lift_apply hv]

lemma finite_smooth (p : Model) (hf : finiteInput (u,v)) : smooth p v := by
  obtain ⟨k,hk⟩ := hf
  intro l
  refine summable_of_ne_finset_zero (s:=Finset.range k) fun j hj => ?_
  have he : v j = 0 := (hk j (le_of_not_gt (mt Finset.mem_range.mpr hj))).2
  rw [he,zero_pow (by decide : 2 ≠ 0),mul_zero]

lemma smooth_wave (p : Model) (H n j : ℕ) (α : ℝ) : smooth p (wave p H n j α) := by
  refine finite_smooth (u:=0) p ⟨n+j+1,?_⟩
  intro k hk
  simp [wave,show k ≠ n by omega,show k ≠ n+j by omega]

def boost (p : Model) (z : Tower) (H n : ℕ) (α : ℝ) :=
  z + lift p (wave p H n 1 α)

lemma boost_base (p : Model) (z : Tower) (H n : ℕ) (α : ℝ) :
    boost p z H n α 0 = z 0 + wave p H n 1 α := by
  rw [boost,Pi.add_apply,lift_base]

lemma boost_mem (hz : z ∈ space p b) (hn : 0 < n) (H : ℕ) (α : ℝ) :
    boost p z H n α ∈ space p b := by
  refine ⟨?_,fun k j => ?_⟩
  · rw [boost_base]
    exact (pair_mean (x:=(0,z 0)) (fast:=false) hn).trans hz.1
  rw [boost_base,boost,Pi.add_apply,lp.coeFn_add,Pi.add_apply,
    hz.2,lift_apply (smooth_wave _ _ _ _ _),lp.coeFn_add,Pi.add_apply,mul_add]

end FoldExit.SmoothInput
