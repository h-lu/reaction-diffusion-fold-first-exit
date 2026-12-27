module

public import Solution.Kernel.PotentialDecay

@[expose] public section

/-! # Compact convergence on translated fast intervals -/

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

def LocalLimit {Y : Type} [NormedAddCommGroup Y] (F : ℕ → ℝ → Y) (G : ℝ → Y) :=
  ∀ T > (0:ℝ), ∀ c > (0:ℝ), ∀ᶠ i in atTop, ∀ s ∈ Icc 0 T, ‖F i s-G s‖ ≤ c

lemma local_of_sequences {Y : Type} [NormedAddCommGroup Y] {F : ℕ → ℝ → Y} {G : ℝ → Y}
    (hG : Continuous G)
    (hs : ∀ (φ : ℕ → ℕ) (x : ℕ → ℝ) (s : ℝ), Tendsto φ atTop atTop → (∀ i, 0 ≤ x i) →
      Tendsto x atTop (𝓝 s) → Tendsto (fun i => F (φ i) (x i)) atTop (𝓝 (G s))) :
    LocalLimit F G := by
  intro T _ c hc
  by_contra h
  have hn : ∃ᶠ i in atTop, ∃ s ∈ Icc 0 T, c < ‖F i s-G s‖ := by
    push Not at h
    exact h
  obtain ⟨φ,hφ,hb⟩ := exists_seq_forall_of_frequently hn
  choose y hy he using hb
  obtain ⟨s,_,ψ,hψ,ht⟩ := isCompact_Icc.tendsto_subseq hy
  have hu := ((hs _ _ s (hφ.comp hψ.tendsto_atTop) (fun i => (hy _).1) ht).sub
    ((hG.tendsto s).comp ht)).norm
  rw [sub_self,norm_zero] at hu
  obtain ⟨i,hi⟩ := (hu.eventually_le_const hc).exists
  exact (he (ψ i)).not_ge hi

lemma translate_limit {Y : Type} [NormedAddCommGroup Y] {G : ℝ → Y} (hG : Continuous G)
    (hx : Tendsto x atTop (𝓝 s)) :
    LocalLimit (fun i t => G (x i+t)) (fun t => G (s+t)) := by
  refine local_of_sequences (hG.comp (continuous_const.add continuous_id)) ?_
  exact fun φ y t hφ _ ht => (hG.tendsto _).comp ((hx.comp hφ).add ht)

lemma evolution_nonneg (p : Model) (A : ℝ → X →L[ℝ] X) (u : X) (t : ℝ) :
    evolution p A u (max t 0) = evolution p A u t := by
  by_cases hA : Continuous A
  · let F := fun t : Ici (0:ℝ) => (path_exists p hA u t.property).choose t.val
    rw [evolution,evolution,dite_eq_left hA,dite_eq_left hA]
    exact congrArg F (show (⟨max (max t 0) 0,le_max_right (max t 0) 0⟩ : Ici (0:ℝ)) =
      ⟨max t 0,le_max_right t 0⟩ from Subtype.ext (max_eq_left (le_max_right t 0)))
  simp only [evolution,hA,dite_false]

lemma evolution_cont (p : Model) (hA : Continuous A) (u : X) : Continuous (evolution p A u) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  let T := max s 0+1
  have ht : max s 0 < T := lt_add_one _
  have hp : 0 ≤ max s 0 := le_max_right _ _
  have hx : Tendsto (fun t => max t 0) (𝓝 s) (𝓝 (max s 0)) :=
    (continuous_id.max continuous_const).tendsto s
  have hi := (evolution_spec p hA u (hp.trans ht.le)).2.1 (max s 0) ⟨hp,ht.le⟩
  have hu := hi.tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hx,(hx.eventually_le_const ht).mono fun _ h => ⟨le_max_right _ _,h⟩⟩)
  simpa only [ContinuousAt,Function.comp_def,evolution_nonneg] using hu

end FoldExit.Kernel
