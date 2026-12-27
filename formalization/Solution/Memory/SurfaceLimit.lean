module

public import Solution.Memory.ContactLimit

@[expose] public section

/-! # A graph increment divided by the slow perturbation amplitude -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Memory
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Inner FoldExit.AiryPole FoldExit.AiryAsymp MeasureTheory
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {n : ℕ} {g : Chart}
    {z : Contact} {x x' : Input} {u u' : Exit} {v w w' : X} {E : ℝ} {F₀ : PassageBox ip B m E}
variable {a b s t r T d c K L M δ ε : ℝ} {y y' W W' : ℝ → X} {ξ ξ' h i : X}
    {D : LagBall ip} {S : StripData ip D B.b} {J : LagRates} {q₀ : ℝ} {A : OperatorWindow ip}
variable {fc : FoldChartParams p} {U : ℝ} {j : ℕ}
variable {H : LinearFeedback p} {ι : Type} {l : Filter ι}

lemma graph_increment (hc : SurfaceBounds fc U) (a : ℝ) (hv : ‖v‖ < fc.fb.gp.R_g) :
    let g := buildChart fc 0
    ‖g.U a v-flat a-liftV g a (flat (avg v)) (Q v)‖ ≤ U*‖Q v‖^2 := by
  intro g
  have hb : |avg v| < fc.fb.gp.R_g :=
    (show ‖avgCLM v‖ ≤ ‖v‖ by simpa using avgCLM.le_of_opNorm_le mean_norm v).trans_lt hv
  have hu : g.U a (flat (avg v)) = flat a := by
    change flat a + graphFluct p fc.fb.hL fc.fb.gp 0 a (flat (avg v)) = _
    rw [graphFluct_flat _ _ _ _ _ hb,add_zero]
  have he : (a,flat (avg v))+((0:ℝ),Q v) = (a,v) := by simp [Q]
  have hx : (a,flat (avg v)) ∈ histSet fc.fb.gp :=
    hist_mem.mpr (by simpa only [Spectral.norm_flat] using hb)
  have hd := JetBound.linear_error (d:=((0:ℝ),Q v)) (show Convex ℝ (histSet fc.fb.gp)
    from convex_univ.prod (convex_ball 0 _)) (hc.jets 0) (by decide) hx
    (by rw [he]; exact hist_mem.mpr hv)
  rw [he,show surface (buildChart fc 0) (a,flat (avg v)) = flat a from hu] at hd
  simp only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] at hd
  exact hd

def fluctuation (g : Chart) (z : Contact) :=
  g.U (critical g z) z.v-flat (critical g z)

lemma normalized_increment (hc : SurfaceBounds fc U) (a : ℝ) (hv : ‖v‖ < fc.fb.gp.R_g)
    (hs : 0 < s) :
    let g := buildChart fc 0
    ‖s⁻¹ • (g.U a v-flat a)-liftV g a (flat (avg v)) (s⁻¹ • Q v)‖ ≤
      U*‖s⁻¹ • Q v‖*‖Q v‖ := by
  intro g
  rw [lift_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)]
  exact (divide_error hs (graph_increment hc a hv)).trans_eq (by ring)

lemma Pulse.surface_limit :
    let g := buildChart ip.rp.fc 0
    Tendsto (fun I => I.s⁻¹ • fluctuation g I.z) (atFold H A) (𝓝 (liftV g 0 0 first)) := by
  intro g
  obtain ⟨U,hU⟩ := surface_bounds ip.rp.fc
  have he := ((Pulse.field_limit (H:=H) (A:=A)).norm.const_mul U).mul Pulse.fluct_limit.norm
  rw [norm_zero,mul_zero] at he
  exact close_limit (lift_limit ip.rp.fc Pulse.critical_limit Pulse.baseline_limit
    Pulse.field_limit) he (fun I => normalized_increment hU _ I.localV I.slow)

end FoldExit.Memory
