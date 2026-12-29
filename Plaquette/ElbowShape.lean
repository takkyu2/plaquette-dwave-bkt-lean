module

public import Plaquette.ElbowSpan
public import Plaquette.WaveSpec
import Mathlib.Tactic.Abel

/-! Choose one fixed pair of arms for an arbitrary nonzero displacement in the plane. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Elbow
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {A B S T : Part n} {u v j : Current n}
variable {p q : Mark n} {P Q : Group n} {l : Form}
variable {F : Family n}


def stride (D : ℕ) (h : Bool) : ℤ := if h then -(↑D+1) else ↑D+1
def arm (D : ℕ) (i h : Bool) : SpinWave.Point :=
  if i then (0,stride D h) else (stride D h,0)

theorem choose_stride {v : ℤ} (hv : v ≠ 0) : ∃ D h, stride D h = v := by
  rcases lt_or_gt_of_ne hv with hn|hn
  · exact ⟨v.natAbs-1,true,by simp [stride];omega⟩
  exact ⟨v.natAbs-1,false,by simp [stride];omega⟩

theorem choose_axis {v : ℤ} (hv : v ≠ 0) : ∃ D h, 0 < D ∧ stride D h - stride 0 h = v := by
  rcases lt_or_gt_of_ne hv with hn|hn
  · exact ⟨v.natAbs,true,by omega,by simp [stride,abs_of_neg hn]⟩
  exact ⟨v.natAbs,false,by omega,by simp [stride];omega⟩

theorem decompose {z : SpinWave.Point} (hz : z ≠ 0) :
    ∃ (l : Form) (i h c : Bool), Usable l ∧
      arm l.left i h - arm l.right (turn l i) (if l.bend then c else h) = z := by
  obtain ⟨u,v⟩ := z
  by_cases hu : u = 0
  · subst u
    obtain ⟨D,h,hd,he⟩ := choose_axis (v:=v) (by intro hv;exact hz (by rw [hv];rfl))
    exact ⟨⟨D,0,false⟩,true,h,false,.inr hd,by simp [turn,arm,he]⟩
  by_cases hv : v = 0
  · subst v
    obtain ⟨D,h,hd,he⟩ := choose_axis hu
    exact ⟨⟨D,0,false⟩,false,h,false,.inr hd,by simp [turn,arm,he]⟩
  obtain ⟨D,h,he⟩ := choose_stride hu
  obtain ⟨E,c,hc⟩ := choose_stride (neg_ne_zero.mpr hv)
  exact ⟨⟨D,E,true⟩,false,h,c,.inl rfl,by simp [turn,arm,he,hc]⟩

theorem branch_end (D : ℕ) (x : Site n) (i h s : Bool) :
    terminal D (branch x i h s) = x + SpinWave.place n (arm D i h) := by
  have he := reach D (branch x i h s)
  rw [root] at he
  rw [sub_eq_iff_eq_add.mp he,add_comm]
  congr 1
  cases h <;> cases i <;> simp [SpinWave.place,arm,stride,branch,step,Prod.smul_mk,nsmul_eq_mul]


theorem choose_arms {x y : SpinWave.Point} (hxy : x ≠ y) :
    ∃ (l : Form) (p : ∀ n, Mark n), Usable l ∧
      ∀ n, first l (p n) = SpinWave.place n x ∧ last l (p n) = SpinWave.place n y := by
  obtain ⟨l,i,h,c,hl,he⟩ := decompose (sub_ne_zero.mpr hxy)
  let z := fun n => SpinWave.place n x - SpinWave.place n (arm l.left i h)
  refine ⟨l,fun n => (branch (z n) i h true,c),hl,fun n => ?_⟩
  have hp (v w : SpinWave.Point) :
      SpinWave.place n (v-w) = SpinWave.place n v - SpinWave.place n w := by
    simp [SpinWave.place]
  have hk := congrArg (SpinWave.place n) he
  rw [hp,hp] at hk
  constructor
  · exact (branch_end ..).trans (sub_add_cancel ..)
  change terminal l.right (branch (pole (branch (z n) i h true)) (turn l i)
    (if l.bend then c else h) _) = _
  rw [root,branch_end]
  unfold z
  rw [sub_add,hk,sub_sub_cancel]


end Elbow
end Plaquette
