module

public import Solution.Analytic.ZeroSlow

@[expose] public section

/-! # An explicit heat trajectory at zero feedback -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Analytic
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E θ t s T L c r δ σ d D ε a : ℝ} {x : Input} {z z' : Contact}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}

lemma psi_zero (hz : ZeroSlow ip) (hy : ReducedWindow ip D₀ n B.b c σ z w) :
    psi p n (buildChart ip.rp.fc n) z = 0 := by
  have he := contact_equilibrium hy
  let g := buildChart ip.rp.fc n
  let a := critical g z
  have hc : ContinuousAt (fun t => g.U t z.v) a :=
    (contDiffAt_graphU_five ip.rp.fc.fb.hL ip.rp.fc.fb.gp n a
      (he.slow.trans_le (inc_g ip))).continuousAt.comp (f := fun t : ℝ => (t,z.v))
        (continuousAt_id.prodMk continuousAt_const)
  have hs : (fun t => source p n g t z.v) =ᶠ[𝓝 a] (fun _ => flat (-1)) :=
    (hc.norm.tendsto.eventually_lt_const he.fast).mono fun t ht => hz n _ _ ht he.slow
  exact hs.deriv_eq.trans (deriv_const _ _)

structure HeatPoint (p : Model) (n : ℕ) (b : ℝ) (w : X) (z : Contact) : Prop where
  lo : b/2 ≤ z.T
  pos : 0 < z.T
  hi : |b-z.T| ≤ b
  value : z.v = flat (b-z.T) + heat p z.T (proj n w)
  lap : FoldExit.lap p z.v (z.V - flat (-1))

lemma heat_point (hz : ZeroSlow ip) (hy : ReducedWindow ip D₀ n B.b c σ z w) :
    HeatPoint p n B.b (w-flat B.b) z := by
  have he := contact_equilibrium hy
  have hp := hy.red.1
  have hb : 0 < B.b := by linarith only [hp,hy.hi]
  refine ⟨by linarith only [hb,hy.lo],hp,abs_le.mpr ⟨by linarith only [hy.hi],
    sub_le_self _ hp.le⟩,?_,?_⟩
  · have hi : (∫ s in (0:ℝ)..z.T, heat p (1*(z.T-s))
        (slow p n (buildChart ip.rp.fc n) (z.path s))) = flat (z.T*(-1)) := by
      suffices heq : (∫ s in (0:ℝ)..z.T, heat p (1*(z.T-s))
          (slow p n (buildChart ip.rp.fc n) (z.path s))) = ∫ _ in (0:ℝ)..z.T, flat (-1) by
        rwa [intervalIntegral.integral_const,sub_zero,← flat_smul] at heq
      refine intervalIntegral.integral_congr ?_
      intro s hs
      rw [uIcc_of_le hp.le] at hs
      have h := red_equilibrium hy hs
      dsimp only
      rw [show slow p n (buildChart ip.rp.fc n) (z.path s) = flat (-1) from
        hz _ _ _ h.fast h.slow,heat_flat p (mul_nonneg zero_le_one (sub_nonneg.mpr hs.2))]
    have hw := (hy.red.2.1.2.2 z.T (right_mem_Icc.mpr hp.le)).2.2
    dsimp only at hw
    rw [hi,sub_zero,one_mul] at hw
    rw [Contact.v,hw,← projCLM_eq_proj n (w-flat B.b),map_sub,projCLM_eq_proj,projCLM_eq_proj,
      proj_flat,← heatCLM_eq_heat p z.T hp.le (proj n w-flat B.b),map_sub,
      heatCLM_eq_heat,heatCLM_eq_heat,heat_flat p hp.le,
      show B.b-z.T = B.b+z.T*(-1) by ring,flat_add]
    abel
  have hw := contact_lap hy
  rwa [driftAt,hz n _ _ he.fast he.slow] at hw

lemma HeatPoint.speed (h : HeatPoint p n b w z) (j : ℕ) :
    (z.V-flat (-1)) j = -μ p j * (Real.exp (-μ p j*z.T) * proj n w j) := by
  rw [h.lap j,h.value,lp.coeFn_add,Pi.add_apply,flat_apply,heat_apply p z.T h.pos.le]
  by_cases hj : j = 0
  · simp [hj,mu_zero]
  simp [hj]

end FoldExit.Analytic
