module

public import Solution.CoeffError.PairBounds

@[expose] public section

/-! # Division and the positive cubic root on the fold coefficient range -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.CoeffError
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {ι H H' : Type} [NormedAddCommGroup H] [NormedAddCommGroup H']
  {s : ι → ℝ} {f g u v : ι → H} {f' g' : ι → H'} {a b c d : ι → ℝ} {C D : ℝ}

structure positivePair (s a b : ι → ℝ) : Prop where
  bounds : paired s a b
  lower : ∃ m > (0:ℝ), ∀ i, m ≤ a i ∧ m ≤ b i

lemma positivePair.constant (hs : ∀ i, 0 ≤ s i) (hc : 0 < C) :
    positivePair s (fun _ => C) (fun _ => C) :=
  ⟨paired.constant hs C,C,hc,fun _ => ⟨le_rfl,le_rfl⟩⟩

lemma positivePair.mul (h : positivePair s a b) (g : positivePair s c d) :
    positivePair s (fun i => a i*c i) (fun i => b i*d i) := by
  obtain ⟨m,hm,h'⟩ := h.lower
  obtain ⟨n,hn,g'⟩ := g.lower
  exact ⟨h.bounds.mul g.bounds,m*n,by positivity,fun i =>
    ⟨mul_le_mul (h' i).1 (g' i).1 hn.le (hm.le.trans (h' i).1),
     mul_le_mul (h' i).2 (g' i).2 hn.le (hm.le.trans (h' i).2)⟩⟩

lemma positivePair.square (h : positivePair s a b) :
    positivePair s (fun i => a i^2) (fun i => b i^2) := by
  simpa only [sq] using h.mul h

lemma positivePair.inv (h : positivePair s a b) :
    paired s (fun i => (a i)⁻¹) (fun i => (b i)⁻¹) := by
  obtain ⟨m,hm,hl⟩ := h.lower
  obtain ⟨C,hc,hb⟩ := h.bounds
  refine pair_of (C := m⁻¹) (by positivity) ?_ (D := C/(m*m)) (by positivity) ?_
  · intro i
    have ha := hm.trans_le (hl i).1
    have hb := hm.trans_le (hl i).2
    rw [Real.norm_of_nonneg (inv_nonneg.mpr ha.le),Real.norm_of_nonneg (inv_nonneg.mpr hb.le)]
    exact ⟨inv_anti₀ hm (hl i).1,inv_anti₀ hm (hl i).2⟩
  intro i
  have ha := hm.trans_le (hl i).1
  have hd := hm.trans_le (hl i).2
  rw [show (a i)⁻¹ - (b i)⁻¹ = (b i-a i)/(a i*b i) by field_simp, norm_div,norm_sub_rev,
    Real.norm_of_nonneg (mul_nonneg ha.le hd.le),div_mul_eq_mul_div]
  exact div_le_div₀ ((norm_nonneg _).trans (hb i).2.2) (hb i).2.2 (by positivity)
    (mul_le_mul (hl i).1 (hl i).2 hm.le ha.le)

lemma paired.div (h : paired s a b) (g : positivePair s c d) :
    paired s (fun i => a i / c i) (fun i => b i / d i) := by
  simpa only [div_eq_mul_inv] using h.mul g.inv

lemma paired.scale (h : paired s a b) (t : ℝ) :
    paired s (fun i => a i / t) (fun i => b i / t) := by
  simpa only [div_eq_mul_inv] using h.mul (paired.constant h.nn t⁻¹)

lemma eta_gap {u v m : ℝ} (hm : 0 < m) (hu : m ≤ u) (hv : m ≤ v) :
    ‖η u - η v‖ ≤ ‖u-v‖ / (η m)^2 := by
  have hu' := hm.trans_le hu
  have hv' := hm.trans_le hv
  have hm' := Inner.eta_positive hm
  have he : η m ≤ η u := Real.rpow_le_rpow hm.le hu (by norm_num)
  have h : η m ^ 2 ≤ η u^2 + η u * η v + η v^2 := by
    have := Inner.eta_positive hu'
    have := Inner.eta_positive hv'
    exact (pow_le_pow_left₀ hm'.le he 2).trans
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
  have heq : (η u-η v)*(η u^2+η u * η v+η v^2) = u-v := by
    calc
      _ = η u^3-η v^3 := by ring
      _ = _ := by rw [Incoming.eta_cube hu',Incoming.eta_cube hv']
  rw [le_div_iff₀ (by positivity),← heq,norm_mul,Real.norm_of_nonneg
    ((sq_nonneg _).trans h)]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

lemma positivePair.root (h : positivePair s a b) :
    positivePair s (fun i => η (a i)) (fun i => η (b i)) := by
  obtain ⟨m,hm,hl⟩ := h.lower
  obtain ⟨C,hc,hb⟩ := h.bounds
  have hm' := Inner.eta_positive hm
  refine ⟨pair_of (Inner.eta_positive hc) ?_ (D := C/(η m)^2) (by positivity) ?_,
    η m,hm',fun i => ⟨Real.rpow_le_rpow hm.le (hl i).1 (by norm_num),
      Real.rpow_le_rpow hm.le (hl i).2 (by norm_num)⟩⟩
  · intro i
    have ha := hm.trans_le (hl i).1
    have hd := hm.trans_le (hl i).2
    have ht := hb i
    rw [Real.norm_of_nonneg ha.le,Real.norm_of_nonneg hd.le] at ht
    rw [Real.norm_of_nonneg (Inner.eta_positive ha).le,Real.norm_of_nonneg (Inner.eta_positive hd).le]
    exact ⟨Real.rpow_le_rpow ha.le ht.1 (by norm_num),Real.rpow_le_rpow hd.le ht.2.1 (by norm_num)⟩
  intro i
  rw [div_mul_eq_mul_div]
  exact (eta_gap hm (hl i).1 (hl i).2).trans (div_le_div_of_nonneg_right (hb i).2.2 (sq_nonneg _))

end FoldExit.CoeffError
