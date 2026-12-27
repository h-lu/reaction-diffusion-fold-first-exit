module

public import Solution.Inner.ActualSpatial

@[expose] public section

/-! # Uniform spatial bounds on the reduced forcing including contact -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t θ M C d K : ℝ} {n : ℕ} {x : Input} {z : Contact} {r : Run} {v w : X}

def reducedHeat (H : SpatialWindow ip) (M : ℝ) :=
  H.C*(1+(2*ip.R_inc+fastSize ip)^2+(2*ip.R_inc+(M+slowSize ip))^2)

lemma reducedHeat_pos (H : SpatialWindow ip) (M : ℝ) : 0 < reducedHeat H M := by
  have := H.hC
  unfold reducedHeat
  positivity

lemma lower_spatial (h : RootField ip n v)
    (hc : chartOK p n (buildChart ip.rp.fc n) B) :
    SpatialBound p ((buildChart ip.rp.fc n).lower v) (2*ip.R_inc+fastSize ip) := by
  let g := buildChart ip.rp.fc n
  have hl := (hc.2.2.2.2.2.2 v h.lower.1 _ h.lower.2.1).1.2.2.2.2.2
  have hz : avg (F p n 0 (g.lower v) v) = 0 := h.lower.2.2.1
  change lap p (g.lower v) (avg (F p n 0 (g.lower v) v) •
    deriv (fun a => g.U a v) (g.low v) - F p n 0 (g.lower v) v) at hl
  rw [hz,zero_smul,zero_sub] at hl
  exact spatial_lap hl h.graph.le ((norm_neg _).trans_le h.fast_size)

lemma reduced_heat (h : Entry S J q₀ n e x z r) (H : SpatialWindow ip)
    (u : UniformPath ip B.b M) (hc : chartOK p n (buildChart ip.rp.fc n) B)
    (ht : θ ∈ Icc (B.b/4) z.T) :
    heatBound p (slow p n (buildChart ip.rp.fc n) (z.path θ)) (reducedHeat H M) := by
  have hf := h.red.field θ ⟨by linarith only [h.hb.1,ht.1],ht.2⟩
  obtain ⟨V,_,hl,_,hv⟩ := ((u.near h.red).2 θ ht).2
  have hg := spatial_lap hl hf.small.le ((norm_sub_le _ _).trans
    (add_le_add hv (slowSize_bound ip n ⟨le_rfl,ip.he_safe_pos.le⟩ hf.graph hf.small)))
  exact (H.slow n 0 _ _ _ _ ⟨le_rfl,H.hE.le⟩ hf.graph hf.small (lower_spatial hf hc) hg).heat

end FoldExit.Inner
