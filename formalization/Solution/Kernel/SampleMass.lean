module

public import Solution.Kernel.SampleLimit

@[expose] public section

/-! # Integrability of the limiting source and convergence of the transported impulse -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Kernel
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Recovery MeasureTheory
variable {p : Model} {s t T a b c d L γ ε τ K C M r z : ℝ} {u v w : X}
  {U V W f g : ℝ → X} {A B D : ℝ → X →L[ℝ] X}
  {i j k : ℕ} {x y e h : ℕ → ℝ} {ξ η : ℕ → X} {α β : ℕ → ℝ → X →L[ℝ] X}
variable {F G : ℕ → ℝ → X} {a₁ b₁ : ℝ → ℝ → X →L[ℝ] X} {l : ℕ → ℝ}

lemma sampled_zero (p : Model) (A B : ℝ → X →L[ℝ] X) (a T : ℝ) (f g : ℝ → X) (r : ℝ) :
    sampled p A B 0 a T f g r = g r + injected p A B (r/a) T (f r) := by
  simp only [sampled,injected,received,propagate,zero_mul,max_self,ContinuousLinearMap.comp_apply,
    heatCLM_eq_heat,heat_zero]

lemma Sample.dominated (H : Sample γ K e l α β F G a₁ b₁ f g)
    (p : Model) (hs : 0 < s) (z : ℕ → ℝ) {U : ℝ → X}
    (hu : ∀ r > (0:ℝ), Tendsto
      (fun i => sampled p (α i) (β i) (z i) (l i) (s/e i) (F i) (G i) r) atTop (𝓝 (U r))) :
    IntegrableOn U (Ioi 0) ∧ Tendsto (fun i => ∫ r in (0:ℝ)..l i*(s/e i),
      sampled p (α i) (β i) (z i) (l i) (s/e i) (F i) (G i) r)
        atTop (𝓝 (∫ r in Ioi (0:ℝ), U r)) := by
  obtain ⟨C,hC,hb⟩ := H.control
  refine truncated_limit (C:=cap γ K C) (H.scale.upper hs) ?_ ?_ hu
  · filter_upwards [H.fast,H.obs,H.scale.pos,hb] with i ha hb' hl hi
    exact sampled_cont ha hb' p _ _ _ hi.1.cont hi.2.cont hl
  filter_upwards [H.fast,H.obs,H.scale.pos,hb] with i ha hb' hl hi
  exact fun _ hr => sampled_le ha hb' p _ hl hi.1 hi.2 hr

lemma Sample.integrable (H : Sample γ K e l α β F G a₁ b₁ f g) (p : Model) :
    IntegrableOn (limitValue p a₁ b₁ f g) (Ioi 0) := by
  refine (H.dominated p one_pos (fun _ => 0) (U:=limitValue p a₁ b₁ f g) ?_).1
  intro r hr
  have h₁ := injected_limit (x:=fun i => r/l i) (y:=fun i => 1/e i)
    (H.stable r hr) H.fast (H.coeff r hr) H.obs (H.observe r hr)
    (H.fast_source r hr) (H.scale.remaining one_pos r) p
  simp only [sampled_zero]
  exact (H.slow_source r hr).add h₁

def total (p : Model) (a₁ b₁ : ℝ → ℝ → X →L[ℝ] X) (f g : ℝ → X) :=
  ∫ r in Ioi (0:ℝ), limitValue p a₁ b₁ f g r

theorem Sample.transport (H : Sample γ K e l α β F G a₁ b₁ f g) (p : Model) (hs : 0 < s) :
    Tendsto (fun i => Deep.advance p (e i)
      (mixed p (α i) (β i) (e i) (l i) (F i) (G i)) (s/e i)) atTop
        (𝓝 (heat p s (total p a₁ b₁ f g))) := by
  have ht := (H.dominated p hs e (U:=fun r => heatCLM p s hs.le (limitValue p a₁ b₁ f g r))
    (fun _ hr => H.point p hs hr)).2
  rw [(heatCLM p s hs.le).integral_comp_comm (H.integrable p),heatCLM_eq_heat] at ht
  obtain ⟨C,_,hb⟩ := H.control
  apply ht.congr'
  filter_upwards [H.fast,H.obs,H.scale.pos,H.scale.positive,hb] with i ha hb' hl he hi
  exact (sample_integral ha hb' p he hl (div_pos hs he).le hi.1.cont hi.2.cont).symm

end FoldExit.Kernel
