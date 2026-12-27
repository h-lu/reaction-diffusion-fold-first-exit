module

public import Solution.CoeffError.LeadingEstimate
public import Solution.Inner.ExpansionFamily

public section

/-! # Uniform extension from the eventual ranks to every positive rank -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.CoeffError
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.Recovery
variable {p : Model} {ip : IncomingParams p} {fc : FoldChartParams p} {gp : GraphParams p}
  {k i j n N l : ℕ} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E θ t : ℝ} {x : Input} {w y v u : X} {z z' : Contact}
variable {h : Setup ip B m E b θ I}
variable {r δ c E' : ℝ} {A₀ : Airy} {f : ℕ → Input → Exit} {U : Set Input}

lemma pad_ranks {ι : Type} {err s : ℕ → ι → ℝ} {N : ℕ}
    (p : Model) (l : ℕ) (hc : 0 < C) (hk : 0 < K)
    (h : ∀ n, 0 < n → ∀ i, err n i ≤ C)
    (hs : ∀ n, 0 < n → ∀ i, 1/q p n ^ l ≤ s n i)
    (he : ∀ n ≥ N, 0 < n → ∀ i, err n i ≤ K*s n i) :
    ∃ M > (0:ℝ), ∀ n > 0, ∀ i, err n i ≤ M*s n i := by
  refine ⟨max K (C*q p N^l),hk.trans_le (le_max_left _ _),?_⟩
  intro n hn i
  have hq := pow_pos (q_pos p n) l
  have ht := (one_div_pos.mpr hq).le.trans (hs n hn i)
  rcases le_total N n with h₁|h₁
  · exact (he n h₁ hn i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht)
  apply (h n hn i).trans
  have hl := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (q_pos p n).le (q_mono p h₁) l) hc.le
  exact le_trans (by field_simp; exact le_rfl : C ≤ C*q p n^l*(1/q p n^l))
    (mul_le_mul (hl.trans (le_max_right _ _)) (hs n hn i)
      (one_div_pos.mpr hq).le (hk.le.trans (le_max_left _ _)))

lemma crude_leading {s t : Terms} (hs : s.bound ≤ C) (ht : t.bound ≤ C) : leading s t ≤ 2*C := by
  unfold leading
  unfold Terms.bound at hs ht
  linarith only [hs,ht,Estimate.nonneg s.E3,Estimate.nonneg t.E3,
    Estimate.sub_triangle s.E0 t.E0,Estimate.sub_triangle s.E2 t.E2,Estimate.sub_triangle s.Elog t.Elog]

lemma all_leading (h : Setup ip B m E b θ I) (hu : UniformPath ip B.b M)
    (H : OperatorWindow ip) (l : ℕ) (hr : r ≤ min B.r b) (hd : δ ≤ min B.δ b)
    (he : expansion p ⟨B.b,B.ρ,r,δ⟩ m A₀ f E') :
    let B' : Box := ⟨B.b,B.ρ,r,δ⟩
    ∃ K > (0:ℝ), ∀ n > 0, ∀ x ∈ ball p B',
      leading (terms p n B' m A₀ f x) (terms p 0 B' m A₀ f x) ≤
        K*(Leakage.entryRate p n 0 I + 1/q p n^l) := by
  intro B'
  obtain ⟨C,hC,hb⟩ := bounded_clocks h.H h.smooth 2
  obtain ⟨L,hL,hf⟩ := low_order h hu H l A₀
  obtain ⟨K,hK,hc⟩ := Estimate.expansion_bound he
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Leakage.large_eventually ip.rp.fc.fb.hL)
  let err := fun n (x : ball p B') =>
    leading (terms p n B' m A₀ f x.val) (terms p 0 B' m A₀ f x.val)
  let s := fun (n : ℕ) (_ : ball p B') => Leakage.entryRate p n 0 I + 1/q p n^l
  suffices ∃ M > (0:ℝ), ∀ n > 0, ∀ i, err n i ≤ M*s n i by
    obtain ⟨M,hm,ht⟩ := this
    exact ⟨M,hm,fun n hn x hx => ht n hn ⟨x,hx⟩⟩
  refine pad_ranks (N := N) p l (C := 2*K) (by positivity) (K := L*(C+1)) (by positivity)
    (fun n _ i => crude_leading (hc n i.val i.property).1 (hc 0 i.val i.property).1) ?_ ?_
  · intro n _ i
    simpa only [amplitude,one_mul] using amplitude_floor p n l I zero_le_one
  intro n hn hn' i
  have hx : i.val ∈ ball p B :=
    subball (le_min_iff.mp hr).1 (le_min_iff.mp hd).1 i.property
  have ht : LocalFlow.tiny p B.b b i.val :=
    ⟨i.property.2.1.trans (le_min_iff.mp hr).2,i.property.2.2.trans (le_min_iff.mp hd).2⟩
  refine (hf (hN n hn) hC.le (hb n hn') i.val ⟨trivial,hx⟩ ht f).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hL.le
  have hp : 0 ≤ Leakage.entryRate p n 0 I := by
    have hq := amplitude_floor p n l I zero_le_one
    rw [amplitude,one_mul] at hq
    linarith only [hq]
  have hq := one_div_pos.mpr (pow_pos (q_pos p n) l)
  unfold s amplitude
  linarith only [hp,mul_pos hC hq]

end FoldExit.CoeffError
