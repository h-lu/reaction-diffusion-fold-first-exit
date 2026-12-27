module

public import Solution.Incoming.EnergyShift
public import Solution.Incoming.EntryResolvent

@[expose] public section

/-! # Quantitative comparison with the frozen trajectory at entry -/

noncomputable section
open Set
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE

variable {p : Model} {ip : IncomingParams p} {n : ℕ} {a b δ γ L T e : ℝ}
    {u v z : ℝ → X} {w u₀ : X} {g : Chart} {B : Box}

def slowSize (ip : IncomingParams p) :=
  ‖G p 0 0 0 0‖ + ip.L_G_e * ip.R_inc + ip.C_Ge * ip.e_safe

lemma slowSize_pos (ip : IncomingParams p) : 0 < slowSize ip := by
  have := one_pos.trans_le ip.hL_G_e_ge
  have := ip.hR_inc_pos
  have := ip.hC_Ge_pos
  have := ip.he_safe_pos
  unfold slowSize
  positivity

lemma slowSize_bound (ip : IncomingParams p) (n : ℕ) {u v : X}
    (he : e ∈ Icc 0 ip.e_safe) (hu : ‖u‖ < ip.R_inc) (hv : ‖v‖ < ip.R_inc) :
    ‖G p n e u v‖ ≤ slowSize ip := by
  have hz : ‖(0:X)‖ < ip.R_inc := by rw [norm_zero]; exact ip.hR_inc_pos
  have h0 : G p n 0 0 0 = proj n (G p 0 0 0 0) := by
    unfold G
    rw [proj_zero,← projCLM_eq_proj n (_ + _),map_add,projCLM_eq_proj,projCLM_eq_proj,proj_flat]
  have h₁ := ip.hG_lip n 0 ⟨le_rfl,ip.he_safe_pos.le⟩ _ _ 0 0 hu hv hz hz
  rw [sub_zero,sub_zero] at h₁
  have h₂ : ‖G p n 0 u v - G p n 0 0 0‖ ≤ ip.L_G_e * ip.R_inc :=
    h₁.trans (mul_le_mul_of_nonneg_left (max_le hu.le hv.le) (zero_le_one.trans ip.hL_G_e_ge))
  have h₃ := (ip.hG_e_lip n e he _ _ hu hv).trans (mul_le_mul_of_nonneg_left he.2 ip.hC_Ge_pos.le)
  have h₄ := norm_sub_norm_le (G p n e u v) (G p n 0 u v)
  have h₅ := norm_sub_norm_le (G p n 0 u v) (G p n 0 0 0)
  have h₆ : ‖G p n 0 0 0‖ ≤ ‖G p 0 0 0 0‖ := by rw [h0]; exact norm_proj_le n _
  unfold slowSize
  linarith only [h₂,h₃,h₄,h₅,h₆]

def slowLayerError (ip : IncomingParams p) (e T : ℝ) :=
  Real.sqrt (e*T) * ip.R_inc + e*T*slowSize ip

def fastLayerError (ip : IncomingParams p) (γ L e T : ℝ) :=
  2 * (ip.C_Fe*e + L*slowLayerError ip e T) / γ

def memoryLayerError (ip : IncomingParams p) (γ L e T : ℝ) :=
  ip.C_Ge * e + L * (fastLayerError ip γ L e T + slowLayerError ip e T) +
    L * (2*L/γ + 1) * slowLayerError ip e T

structure Layer (ip : IncomingParams p) (n : ℕ) (g : Chart) (a b δ e T : ℝ)
    (u₀ w : X) (u v z : ℝ → X) : Prop where
  time : 0 ≤ T
  size : e ∈ Icc 0 ip.e_safe
  fast : mild p n 1 0 (Icc 0 T) u₀ (fun t => F p n e (u t) (v t)) u
  slow : mild p n e 0 (Icc 0 T) w (fun t => e • G p n e (u t) (v t)) v
  frozen : mild p n 1 0 (Icc 0 T) u₀ (fun t => F p n 0 (z t) w) z
  entry : NearField ip b δ w
  entryLower : onLower p n g w
  entryGraph : NearField ip a δ (g.lower w)
  near : ∀ t ∈ Icc 0 T, NearField ip a δ (u t) ∧ NearField ip b δ (v t) ∧
    NearField ip a δ (z t) ∧ onLower p n g (v t) ∧ NearField ip a δ (g.lower (v t))

lemma Layer.slow_error (h : Layer ip n g a b δ e T u₀ w u v z) (t : ℝ) (ht : t ∈ Icc 0 T) :
    spatial p 0 (v t - w) ≤ slowLayerError ip e T := by
  have he := h.size.1
  have ht' := mul_le_mul_of_nonneg_left ht.2 he
  refine (energy_slow_displacement he ht h.slow (M := slowSize ip) ?_).trans ?_
  · intro x hx
    obtain ⟨hu,hv,_⟩ := h.near x ⟨hx.1,hx.2.trans ht.2⟩
    exact slowSize_bound ip n h.size hu.small hv.small
  exact add_le_add (mul_le_mul (Real.sqrt_le_sqrt ht') h.entry.small.le
    (norm_nonneg _) (Real.sqrt_nonneg _)) (mul_le_mul_of_nonneg_right ht' (slowSize_pos ip).le)

lemma Layer.fast_error (h : Layer ip n g a b δ e T u₀ w u v z)
    (d : ScalarDamping p a b δ γ L) :
    ∀ t ∈ Icc 0 T, spatial p 0 (u t - z t) ≤ fastLayerError ip γ L e T := by
  have hF := one_pos.trans_le ip.hL_F_e_ge
  have hm : 0 ≤ ip.C_Fe * e + L * slowLayerError ip e T := by
    have := ip.hC_Fe_pos
    have := ip.hR_inc_pos
    have := h.size.1
    have := h.time
    have := d.bound
    have := slowSize_pos ip
    unfold slowLayerError
    positivity
  have hf : ContinuousOn (fun t => F p n e (u t) (v t)) (Icc 0 T) :=
    contOn_of_lip2 hF h.fast.2.1 h.slow.2.1 fun s hs t ht =>
      ip.hF_lip _ _ h.size _ _ _ _ (h.near _ hs).1.small (h.near _ hs).2.1.small
        (h.near _ ht).1.small (h.near _ ht).2.1.small
  have hz : ContinuousOn (fun t => F p n 0 (z t) w) (Icc 0 T) :=
    contOn_of_lip2 (f := F p n 0) hF h.frozen.2.1 continuousOn_const fun s hs t ht =>
      ip.hF_lip _ _ ⟨le_rfl,ip.he_safe_pos.le⟩ _ _ _ _ (h.near _ hs).2.2.1.small h.entry.small
        (h.near _ ht).2.2.1.small h.entry.small
  apply energy_shift_comparison h.time d.decay hm h.fast h.frozen hf hz
  intro t ht
  obtain ⟨hu,hv,hz',_⟩ := h.near _ ht
  have he := (energy_le p _).trans (ip.hF_e_lip n e h.size _ _ hu.small hv.small)
  have hs := d.shift_difference hu hz' hv h.entry (h.fast.2.2 t ht).1 (h.frozen.2.2 t ht).1
  have hslow := mul_le_mul_of_nonneg_left (h.slow_error _ ht) d.bound
  rw [show F p n e (u t) (v t) - F p n 0 (z t) w - (-γ) • (u t - z t) =
    (F p n e (u t) (v t) - F p n 0 (u t) (v t)) +
    (F p n 0 (u t) (v t) - F p n 0 (z t) w - (-γ) • (u t - z t)) by abel]
  refine (energy_triangle p _ _).trans ((add_le_add he hs).trans ?_)
  linarith only [hslow]

theorem Layer.memory_error (h : Layer ip n g a b δ e T u₀ w u v z)
    (hc : chartOK p n g B) (d : ScalarDamping p a b δ γ L)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    spatial p 0 ((G p n e (u t) (v t) - FoldExit.slow p n g (v t)) -
      (G p n 0 (z t) w - FoldExit.slow p n g w)) ≤ memoryLayerError ip γ L e T := by
  obtain ⟨hu,hv,hz,hon,hg⟩ := h.near _ ht
  have he := (energy_le p _).trans (ip.hG_e_lip n e h.size _ _ hu.small hv.small)
  have hf := (d.slow_both n hu hz hv h.entry).trans
    (mul_le_mul_of_nonneg_left (add_le_add (h.fast_error d _ ht) (h.slow_error _ ht)) d.bound)
  have hd := d.slow_distance hc hv h.entry hg h.entryGraph hon h.entryLower
  have hl := d.bound
  have hγ := d.decay
  have hs := hd.trans (mul_le_mul_of_nonneg_left (h.slow_error _ ht) (by positivity))
  rw [sub_sub_sub_comm]
  refine (energy_dist p _ 0 _).trans ?_
  rw [sub_zero,zero_sub,← coefficients_norm p (-_),map_neg,norm_neg,coefficients_norm]
  exact add_le_add ((energy_dist p _ (G p n 0 (u t) (v t)) _).trans (add_le_add he hf)) hs

end FoldExit.Incoming
