module

public import Solution.Upper.ExceptionalPower
public import Solution.Entry.RegularLevels
public import Solution.Smoothing.SmoothRegion

@[expose] public section

/-! # Common parameters for coefficient comparison and observation estimates -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Upper
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.Recovery FoldExit.ReducedError FoldExit.CoeffError FoldExit.Transport
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T e σ L c r δ : ℝ} {x : Input} {U : Set Input}
  {i j n N l d : ℕ} {h : Setup ip B m E b θ I} {P : Paths h l e σ}
  {G₀ : SpatialWindow ip} {H : OperatorWindow ip} {f : ℕ → Input → Exit} {A₀ : Airy}

def restrictBox (Q : PassageBox ip B m E) (hr : r ≤ B.r) (hd : δ ≤ B.δ)
    (he : E' ∈ Ioc 0 E) : PassageBox ip ⟨B.b,B.ρ,r,δ⟩ m E' :=
  let L := Q.layer
  ⟨⟨L.D,L.S,L.J,L.q₀,L.δ,L.γ,L.L,L.damping,L.window.restrict hr hd he,L.scale,
    hr.trans L.fast,hd.trans L.slow,he.2.trans L.cutoff⟩,
    Q.M,Q.path,Q.C,Q.speed,Q.level,fun n _ hx => Q.margin n _ (subball hr hd hx)⟩

structure Context (h : Setup ip B m E b θ I) where
  op : OperatorWindow ip
  space : SpatialWindow ip
  box : PassageBox ip B m E
  reg : Entry.RegularPoint p B.b
  idx : index p B = I.idx
  fast : 0 < B.r
  slow : 0 < B.δ
  unit : E < 1
  inside : B.b < ip.R_inc

def available (p : Model) (B : Box) (E : ℝ) :=
  ∃ (ip : IncomingParams p) (m : Family) (b θ : ℝ) (I : Leakage.Branch) (h : Setup ip B m E b θ I), Nonempty (Context h)

theorem contexts (ha : admissible p) : small p (available p) := by
  obtain ⟨ip,A,G₀,R,hR,hw⟩ := regular_family ha
  obtain ⟨l,hl,h⟩ := Entry.regular_levels ha hw
  refine ⟨min l ip.R_inc,lt_min hl ip.hR_inc_pos,?_⟩
  intro a ha' ρ hρ
  have hi := ha'.2.trans_le (min_le_right _ _)
  obtain ⟨hs,hc,r,hr,δ,hd,E,he,hf⟩ := h a ⟨ha'.1,ha'.2.trans_le (min_le_left _ _)⟩
    ρ ⟨hρ.1,hρ.2.trans_le (min_le_left _ _)⟩
  have he' : min E R ∈ Ioc 0 E := ⟨lt_min he.1 hR.pos,min_le_left _ _⟩
  have he₁ := he'.2.trans_lt he.2
  refine ⟨hs,hc,r,hr,δ,hd,min E R,⟨he'.1,he₁⟩,?_⟩
  intro r' hr' δ' hd'
  obtain ⟨hp,m,⟨Q⟩⟩ := hf r' hr' δ' hd'
  let B : Box := ⟨a,ρ,r',δ'⟩
  let F : PassageBox ip B m (min E R) := restrictBox Q le_rfl le_rfl he'
  obtain ⟨I,hI⟩ := Leakage.choose_branch p B
  obtain ⟨b,θ,⟨h⟩⟩ := setup_exists ha F.layer.window hR he₁.le (min_le_right _ _)
    hr'.1.le hd'.1.le hi hp hI
  exact ⟨ip,m,b,θ,I,h,⟨⟨A,G₀,F,hp,hI,hr'.1,hd'.1,he₁,hi⟩⟩⟩

end FoldExit.Upper
