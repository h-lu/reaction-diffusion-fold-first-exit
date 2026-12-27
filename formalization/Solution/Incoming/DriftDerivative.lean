module

public import Solution.Incoming.VelocityArc

@[expose] public section

/-! # The leading singular derivative of the reduced forcing -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {n : ℕ}
    {v w : X} {b c σ M θ s t d : ℝ} {z : Contact} {J : LagRates}

lemma UniformPath.root_slope (u : UniformPath ip b M)
    (h : ReducedWindow ip D n b c σ z w) (q : RootTube ip D n b z J) :
    rootSlope p n (buildChart ip.rp.fc n) z ≤ 4 := by
  apply Real.sqrt_le_iff.mpr
  have h₀ : 0 < κ p n (buildChart ip.rp.fc n) z := by linarith only [q.k]
  refine ⟨by norm_num,(div_le_iff₀ h₀).mpr ?_⟩
  linarith only [q.k,(u.near h).1.2]

def driftAmplitude (p : Model) (n : ℕ) (g : Chart) (z : Contact) :=
  rootSlope p n g z • psi p n g z

lemma drift_error {a k r P L H R : ℝ} {U Y Z : X} (hr : 0 < r) (hk : k ∈ Icc (0:ℝ) 4)
    (ha : |a-k/(2*Real.sqrt r)| ≤ P) (hy : ‖Y‖ ≤ H)
    (hz : ‖Y-Z‖ ≤ L * Real.sqrt r) (hu : ‖U‖ ≤ R) :
    ‖a • Y + U - (2*Real.sqrt r)⁻¹ • k • Z‖ ≤ P*H + 2*L + R := by
  have hp := (abs_nonneg _).trans ha
  have hs := Real.sqrt_pos.mpr hr
  have hd : 0 < 2*Real.sqrt r := by positivity
  have hl := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hz) hs
  have h₁ : ‖(a-k/(2*Real.sqrt r)) • Y‖ ≤ P*H := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul ha hy (norm_nonneg _) hp
  have h₂ : ‖(k/(2*Real.sqrt r)) • (Y-Z)‖ ≤ 2*L := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hk.1 hd.le)]
    exact (mul_le_mul (div_le_div_of_nonneg_right hk.2 hd.le) hz
      (norm_nonneg _) (by positivity)).trans_eq (by field_simp; ring)
  have he : a • Y + U - (2*Real.sqrt r)⁻¹ • k • Z =
      (a-k/(2*Real.sqrt r)) • Y + (k/(2*Real.sqrt r)) • (Y-Z) + U := by
    rw [smul_smul,sub_smul,smul_sub,div_eq_mul_inv,mul_comm k]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) hu)

def sourceRate (A : OperatorWindow ip) (J : LagRates) (M : ℝ) :=
  J.B*(A.Gbound*(5/4)) + 2*(slopeFactor A * pathFactor ip M) + sourceFieldBound ip * M

lemma UniformPath.source_rate (u : UniformPath ip b M)
    (h : ReducedWindow ip D n b c σ z w) (q : RootTube ip D n b z J)
    (hc : chartOK p n (buildChart ip.rp.fc n) B) (A : OperatorWindow ip)
    (hb : 0 < b) (hT : z.T ≤ 1) (ht : t ∈ Ioo (b/4) z.T) :
    let g := buildChart ip.rp.fc n
    ∃ R : X, ‖R‖ ≤ sourceRate A J M ∧
      HasDerivWithinAt (fun y => slow p n g (z.path y))
        ((2*Real.sqrt (z.T-t))⁻¹ • driftAmplitude p n g z + R) (Iic t) t := by
  intro g
  have h₀ := (by positivity : 0 < b/4).trans ht.1
  have hf := h.field t ⟨h₀.le,ht.2.le⟩
  have ht' := Ioo_subset_Ico_self ht
  obtain ⟨V,hp,hl,hv,hm⟩ := ((u.near h).2 t (Ioo_subset_Icc_self ht)).2
  have hd := hf.source_split (P := z.path) (t := t) hc (h.red.2.2.2.2.1 t ⟨h₀.le,ht.2⟩) rfl hv
  have hs := q.speed_error ht' ((sub_le_self _ h₀.le).trans hT) hp hl
  have hu := (hf.source_field hc V).trans
    (mul_le_mul_of_nonneg_left hm (sourceFieldBound_pos ip).le)
  have he := drift_error (sub_pos.mpr ht.2) ⟨Real.sqrt_nonneg _,u.root_slope h q⟩
    hs (hf.slope_norm A hc) (u.slope A h hc hb hT ht') hu
  exact ⟨_,he,hd.congr_deriv (by unfold driftAmplitude rootSlope g; abel)⟩

end FoldExit.Incoming
