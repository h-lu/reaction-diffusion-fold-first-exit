module

public import Solution.Memory.PoleShift

public section

/-! # Time differences for the actual coefficients selected in the expansion -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Memory
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Inner FoldExit.AiryPole FoldExit.AiryAsymp MeasureTheory
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {n : ℕ} {g : Chart}
    {z : Contact} {x x' : Input} {u u' : Exit} {v w w' : X} {E : ℝ} {F : PassageBox ip B m E}
variable {k ν₀ c d b b' χ K s t r T T' : ℝ} {α : ℝ}

lemma shift_contact (hk : 0 < κ p n (buildChart ip.rp.fc n) z)
    (hν : 0 < ν p n (buildChart ip.rp.fc n) z)
    (ht : (ScalarData.ofContact ip.rp.fc n z w).poleLimit T)
    (ht' : (ScalarData.ofContact ip.rp.fc n z w').poleLimit T') :
    let g := buildChart ip.rp.fc n
    T-T' = -Av p n g z (w-w')/ν p n g z := by
  intro g
  rw [map_sub]
  exact pole_shift (c := cubic p n g z) (α := mixed ip.rp.fc n z z.V)
    (d := Av p n g z (psi p n g z)) (χ := readout p n g z (stableValue ip.rp.fc n z))
    hk hν ht ht'

theorem selected_time (h : selected ip B m n x u) (h' : selected ip B m n x' u')
    (hs : x.2 = x'.2) :
    let z := contact p n m x
    let g := buildChart ip.rp.fc n
    ∃ y W w y' W' w', FirstCorrection ip m n x y W w ∧ FirstCorrection ip m n x' y' W' w' ∧
      0 < ν p n g z ∧ u.1-u'.1 = -Av p n g z (w-w')/ν p n g z := by
  intro z g
  have he : contact p n m x' = z := by unfold z contact; rw [hs]
  obtain ⟨y,W,w,T,_,Z,hc,hb,ht,rfl⟩ := h
  obtain ⟨y',W',w',T',_,Z',hc',_,ht',rfl⟩ := h'
  refine ⟨y,W,w,y',W',w',hc,hc',hb.npos,?_⟩
  rw [he] at ht' ⊢
  simp only [exitThird,timeValue,z,g,add_sub_add_right_eq_sub]
  exact shift_contact (ip := ip) hb.kpos hb.npos ht ht'

end FoldExit.Memory
