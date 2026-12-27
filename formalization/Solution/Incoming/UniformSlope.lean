module

public import Solution.Incoming.SourceModulus

@[expose] public section

/-! # Uniform square-root modulus at reduced contact -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {n : ℕ}
    {v w : X} {b c σ M θ : ℝ} {z : Contact}

def pathFactor (ip : IncomingParams p) (M : ℝ) :=
  Real.sqrt (12/5 * (1+2*ip.rp.fc.fb.C_z)) * Real.sqrt M + M

lemma pathFactor_pos (ip : IncomingParams p) (hM : 0 < M) : 0 < pathFactor ip M :=
  add_pos_of_nonneg_of_pos (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hM

lemma RootField.close (h : RootField ip n v) (h' : RootField ip n w)
    {d : ℝ} (hd : d ∈ Ioc (0:ℝ) 1) (hM : 0 < M) (hv : ‖v-w‖ ≤ M*d) :
    rootDistance (buildChart ip.rp.fc n) v w ≤ pathFactor ip M * Real.sqrt d := by
  have hl := low_holder_half ip.rp.fc n h.lower h'.lower
  rw [pathFactor,add_mul,rootDistance]
  refine add_le_add (hl.trans ?_) (hv.trans (mul_le_mul_of_nonneg_left ?_ hM.le))
  · rw [mul_assoc,← Real.sqrt_mul hM.le]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv) (Real.sqrt_nonneg _)
  · exact (Real.mul_self_sqrt hd.1.le).symm.trans_le
      (mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hd.2))

lemma ReducedWindow.contact_slope (h : ReducedWindow ip D n b c σ z w)
    (hc : chartOK p n (buildChart ip.rp.fc n) B) :
    let g := buildChart ip.rp.fc n
    sourceSlope p n g (g.low z.v,z.v) = psi p n g z := by
  intro g
  have ht := right_mem_Icc.mpr h.red.1.le
  have he : g.low z.v = critical g z :=
    (h.red.2.2.1 _ ht).2.2.2.2.2.1 h.red.2.2.2.2.2.1
  rw [psi,← he]
  exact (sourceSlope_eq ip.rp.fc.fb.hL (h.invariance hc _ ht)).1

lemma UniformPath.slope (u : UniformPath ip b M) (A : OperatorWindow ip)
    (h : ReducedWindow ip D n b c σ z w) (hc : chartOK p n (buildChart ip.rp.fc n) B)
    (hb : 0 < b) (hT : z.T ≤ 1) (ht : θ ∈ Ico (b/4) z.T) :
    let g := buildChart ip.rp.fc n
    ‖sourceSlope p n g (g.low (z.path θ),z.path θ)-psi p n g z‖ ≤
      slopeFactor A * pathFactor ip M * Real.sqrt (z.T-θ) := by
  intro g
  have hθ := (by positivity : 0 < b/4).trans_le ht.1
  have hf := h.field θ ⟨hθ.le,ht.2.le⟩
  have hf' := h.field z.T (right_mem_Icc.mpr h.red.1.le)
  have hd : z.T-θ ∈ Ioc (0:ℝ) 1 := ⟨sub_pos.mpr ht.2,(sub_le_self _ hθ.le).trans hT⟩
  have hv := ((u.near h).2 θ (Ico_subset_Icc_self ht)).1
  rw [← h.contact_slope hc,mul_assoc]
  exact (hf.slope_gap hf' hc A).trans
    (mul_le_mul_of_nonneg_left (hf.close hf' hd u.pos hv) (slopeFactor_pos A).le)

def poleFactor (A : OperatorWindow ip) (J : LagRates) (M : ℝ) :=
  poleBound ip J A.size (slopeFactor A * pathFactor ip M)

lemma poleFactor_nonneg (A : OperatorWindow ip) (J : LagRates) (hM : 0 < M) :
    0 ≤ poleFactor A J M :=
  poleBound_nonneg ip J A.positive.le (mul_nonneg (slopeFactor_pos A).le (pathFactor_pos ip hM).le)

lemma UniformPath.pole (u : UniformPath ip b M) (A : OperatorWindow ip)
    (h : ReducedWindow ip D n b c σ z w) (hc : chartOK p n (buildChart ip.rp.fc n) B)
    {J : LagRates} (tube : RootTube ip D n b z J)
    (hb : 0 < b) (hT : z.T ≤ 1) (ht : θ ∈ Ico (b/4) z.T) :
    ‖incomingK ip.rp.fc n (z.path θ)+(z.T-θ)⁻¹ • contactResidue p n (buildChart ip.rp.fc n) z‖ ≤
      poleFactor A J M / Real.sqrt (z.T-θ) := by
  have hθ := (by positivity : 0 < b/4).trans_le ht.1
  have hh : θ ∈ Icc 0 z.T := ⟨hθ.le,ht.2.le⟩
  obtain ⟨V,hp,hl,_⟩ := h.velocity ⟨hθ,ht.2⟩
  exact tube.pole_bound ht ((sub_le_self _ hθ.le).trans hT) hp hl
    ((h.field _ hh).bounds A) (h.invariance hc _ hh) (u.slope A h hc hb hT ht)

end FoldExit.Incoming
