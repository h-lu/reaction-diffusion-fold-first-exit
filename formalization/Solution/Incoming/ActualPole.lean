module

public import Solution.Incoming.LagNear

@[expose] public section

/-! # Uniform bounds for the compensated actual slow source -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {n : ℕ} {b e s t I Y M L : ℝ}
    {u v : ℝ → X} {z : Contact} {J : LagRates} {B : Box}

def lagLeading (C : LagConstants ip D J I Y) (b : ℝ) :=
  I + 1/(b/2) + (C.remainder+1)/J.c

lemma lagLeading_pos (C : LagConstants ip D J I Y) (hb : 0 < b) : 0 < lagLeading C b := by
  have := C.hI
  have := C.remainder_pos
  have := J.hc
  unfold lagLeading
  positivity

def actualFactor (A : OperatorWindow ip) (C : LagConstants ip D J I Y) (b L : ℝ) :=
  lagFactor A Y L C.K C.W + lagLeading C b * (A.Gbound*(5/4))

def actualRegular (A : OperatorWindow ip) (C : LagConstants ip D J I Y) (b L M : ℝ) :=
  actualFactor A C b L + slopeFactor A * pathFactor ip (J.δ+M) + slowLip ip*C.P

lemma actualFactor_pos (A : OperatorWindow ip) (C : LagConstants ip D J I Y)
    (hb : 0 < b) (hL : 0 ≤ L) : 0 < actualFactor A C b L :=
  add_pos_of_nonneg_of_pos (lagFactor_nonneg A C.hY hL C.K C.W)
    (mul_pos (lagLeading_pos C hb) (mul_pos A.hG (by norm_num)))

lemma actualRegular_pos (A : OperatorWindow ip) (C : LagConstants ip D J I Y)
    (hb : 0 < b) (hL : 0 ≤ L) (hM : 0 < M) : 0 < actualRegular A C b L M :=
  add_pos_of_pos_of_nonneg (add_pos (actualFactor_pos A C hb hL)
    (mul_pos (slopeFactor_pos A) (pathFactor_pos ip (add_pos J.hδ hM))))
    (mul_nonneg (slowLip_pos ip).le C.hP)

lemma LagRun.reaction (h : LagRun ip D n b e s t I Y z u v)
    (C : LagConstants ip D J I Y) (hz : RootTube ip D n b z J)
    (ht : C.M * η e ^ 2 ≤ z.T-e*t) (A : OperatorWindow ip)
    (hc : chartOK p n (buildChart ip.rp.fc n) B) (hL : GraphRemainder ip L)
    (he : e < ip.R_inc) :
    let g := buildChart ip.rp.fc n
    let d := z.T-e*t
    ‖departure ip n e (u t) (v t) - lag g u v t • sourceSlope p n g (g.low (v t),v t)‖ ≤
      lagFactor A Y L C.K C.W * (e + e^2/d^(5/2:ℝ)) := by
  intro g d
  have hx := right_mem_Icc.mpr h.hst
  have hv := (h.fields_end C hz ht).1
  obtain ⟨_,_,hξ,hw,_⟩ := h.tracking C hz ht t hx
  have hd := (h.window (overlap_scale h.he.1 C.hM ht).1 hx).2
  have hu := (h.inc t ⟨h.hs.le.trans h.hst,le_rfl⟩).1
  exact (hL.source_error A hc ⟨h.he.1,he⟩ hu hv (h.transv _ hx)).trans
    (lag_source_size A.hG.le C.hY hL.pos.le C.hW h.he.1 hd hξ.le hw)

lemma Entry.actual_pole {S : StripData ip D B.b} {q₀ : ℝ} {x : Input} {r : Run}
    (h : Entry S J q₀ n e x z r) (C : LagConstants ip D J S.I S.Y)
    (A : OperatorWindow ip) (hc : chartOK p n (buildChart ip.rp.fc n) B)
    (hL : GraphRemainder ip L) (hM : UniformPath ip B.b M)
    (he : e < ip.R_inc) {θ : ℝ}
    (ht : θ ∈ Icc (B.b/4) (z.T - max C.M (4*C.K/B.ρ)*η e^2)) :
    let d := z.T-θ
    ‖normalizedSource ip n r z e θ + d⁻¹ • contactResidue p n (buildChart ip.rp.fc n) z‖ ≤
      actualRegular A C B.b L M * logWeight d / Real.sqrt d +
        (actualFactor A C B.b L * e)*d^(-(5/2:ℝ)) := by
  intro d
  have ht' : e*(θ/e) ∈ Icc (B.b/4) (z.T - max C.M (4*C.K/B.ρ)*η e^2) := by
    rwa [mul_div_cancel₀ _ h.he.1.ne']
  have hr := (div_le_iff₀' h.he.1).mpr (ht.2.trans (h.separation C le_rfl).le)
  have hj := h.join hr ht'.1
  have h₀ : C.M*η e^2 ≤ z.T - e*(θ/e) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ (4*C.K/B.ρ)) (sq_nonneg _)).trans
      (by linarith only [ht'.2])
  have hd := (hj.window (overlap_scale h.he.1 C.hM h₀).1 (right_mem_Icc.mpr hj.hst)).2
  have hf := hj.reaction C h.tube h₀ A hc hL he
  have hξ := h.leading C le_rfl ht'
  have hZ := (hj.fields_end C h.tube h₀).1.slope_norm A hc
  have hP := hj.slope_gap C h.tube h₀ A hc hM h.red
  have hG := hj.slow_gap C h.tube h₀
  dsimp only at hf hξ hZ hP hG
  rw [mul_div_cancel₀ _ h.he.1.ne'] at hd hf hξ hP hG
  exact lag_cancellation h.he.1 hd h.tube.k (lagFactor_nonneg A C.hY hL.pos.le C.K C.W)
    (lagLeading_pos C h.hb.1).le (mul_nonneg A.hG.le (by norm_num : (0:ℝ) ≤ 5/4))
    (mul_nonneg (slopeFactor_pos A).le (pathFactor_pos ip (add_pos J.hδ hM.pos)).le)
    (F := G p n e (r.u (θ/e)) (r.v (θ/e))) (G := slow p n (buildChart ip.rp.fc n) (r.v (θ/e)))
    (L := slowLip ip*C.P) hf hξ hZ hP hG

end FoldExit.Incoming
