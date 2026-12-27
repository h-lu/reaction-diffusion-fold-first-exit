module

public import Solution.Transport.GapEnergy

@[expose] public section

/-! # Linearization at the untruncated orbit with a quadratic mean error -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Transport
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.Recovery FoldExit.ReducedError FoldExit.CoeffError
variable {p : Model} {ip : IncomingParams p} {fc : FoldChartParams p} {gp : GraphParams p}
  {k i j n N l : ℕ} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E θ t s T e σ L D₀ : ℝ} {x : Input} {w y v u : X} {z z' : Contact}
  {r r' : Run} {h : Setup ip B m E b θ I} {H : OperatorWindow ip}
variable {Y : ℝ} {u' v' V W : X}
variable {D : LagBall ip} {S : StripData ip D B.b} {J : LagRates} {q₀ : ℝ}
variable {P : Paths h l e σ}

def slope (ip : IncomingParams p) (a : ℝ) (v : X) :=
  deriv (fun b => speed p 0 (chart ip) b v) a

def flux (ip : IncomingParams p) (x : ℝ × X) := speed p 0 (chart ip) x.1 x.2

lemma slope_eq {a : ℝ} (c : VelocityBounds ip.rp.fc C)
    (ha : (a,v) ∈ Inner.domain ip.rp.fc.fb.gp) :
    slope ip a v = fderiv ℝ (flux ip) (a,v) (1,0) := by
  have hd : DifferentiableAt ℝ (flux ip) (a,v) := (c.chart 0 _ ha).diff (by decide)
  exact (hd.hasFDerivAt.comp_hasDerivAt (l := flux ip) a
    ((hasDerivAt_id a).prodMk (hasDerivAt_const a v))).deriv

lemma slope_change {a d : ℝ} (c : VelocityBounds ip.rp.fc C)
    (ha : (a,v) ∈ Inner.domain ip.rp.fc.fb.gp)
    (hb : (d,w) ∈ Inner.domain ip.rp.fc.fb.gp) :
    |slope ip a v - slope ip d w| ≤ C*‖(a,v)-(d,w)‖ := by
  have hf : ∀ x ∈ Inner.domain ip.rp.fc.fb.gp, JetBound 3 (fderiv ℝ (flux ip)) x C :=
    fun _ hx => (c.chart 0 _ hx).derivative
  have h₁ := JetBound.lipschitz (domain_convex _) hf (by decide) hb ha
  have h₂ := ContinuousLinearMap.le_of_opNorm_le _ h₁ ((1:ℝ),(0:X))
  rw [slope_eq c ha,slope_eq c hb]
  simpa only [sub_apply,Real.norm_eq_abs,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,
    norm_zero,abs_one,max_eq_left zero_le_one,mul_one] using h₂

lemma speed_linear {a d : ℝ} (c : VelocityBounds ip.rp.fc C)
    (ha : (a,v) ∈ Inner.domain ip.rp.fc.fb.gp)
    (hb : (d,w) ∈ Inner.domain ip.rp.fc.fb.gp) :
    |speed p 0 (chart ip) a v - speed p 0 (chart ip) d w - slope ip d w*(a-d)| ≤
      C*‖v-w‖ + C*|a-d|^2 := by
  have hh : (a,w) ∈ Inner.domain ip.rp.fc.fb.gp :=
    domain_iff.mpr ⟨(domain_iff.mp ha).1,(domain_iff.mp hb).2⟩
  have hd : (d,w)+(a-d) • ((1:ℝ),(0:X)) = (a,w) := by
    ext <;> simp
  have hf : ∀ x ∈ Inner.domain ip.rp.fc.fb.gp, JetBound 4 (flux ip) x C := c.chart 0
  have h₁ := JetBound.linear_error (domain_convex _) hf (by decide) hb
    (d := (a-d) • ((1:ℝ),(0:X))) (by rwa [hd])
  rw [hd,map_smul,smul_eq_mul,← slope_eq c hb,mul_comm (a-d),norm_smul,Real.norm_eq_abs,
    Real.norm_eq_abs,show ‖((1:ℝ),(0:X))‖ = 1 by simp [Prod.norm_def],mul_one] at h₁
  have h₂ := JetBound.lipschitz (domain_convex _) hf (by decide) hh ha
  simp only [Real.norm_eq_abs,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,abs_zero,
    max_eq_right (norm_nonneg _)] at h₂
  change |flux ip (a,v) - flux ip (d,w) - _| ≤ _
  rw [show flux ip (a,v) - flux ip (d,w) - slope ip d w*(a-d) =
    (flux ip (a,v)-flux ip (a,w)) + (flux ip (a,w)-flux ip (d,w)-slope ip d w*(a-d)) by ring]
  exact (abs_add_le _ _).trans (add_le_add h₂ h₁)

end FoldExit.Transport
