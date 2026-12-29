module

public import Plaquette.Lift
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Two integer Rayleigh vectors and affine upper roofs for X and Y,
validated over each half of the parameter rectangle. -/

@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Local

def half0 : Box := ⟨120,180,-8,52⟩
def half1 : Box := ⟨180,240,-8,52⟩

def trial0 : Five := ![100,107,72,62,-2]
def trial1 : Five := ![100,107,64,53,-4]

def yRoof0 : Plane := ⟨113109,-14024,0,30000⟩
def yRoof1 : Plane := ⟨108015,-11760,0,30000⟩
def xRoof0 : Plane := ⟨29192070804,-1242982304,14081520000,7302120000⟩
def xRoof1 : Plane := ⟨26777574600,-967987200,12846720000,6788400000⟩

theorem xRoof0_ok : band18.vertices xRoof0 half0 = true := by decide +kernel
theorem yRoof0_ok : band66.vertices yRoof0 half0 = true := by decide +kernel
theorem xRoof1_ok : band18.vertices xRoof1 half1 = true := by decide +kernel
theorem yRoof1_ok : band66.vertices yRoof1 half1 = true := by decide +kernel

theorem mass0 : mass trial0 = 243404 := by
  norm_num [mass,trial0,dotProduct,coords,gE,Fin.sum_univ_succ]

theorem mass1 : mass trial1 = 226280 := by
  norm_num [mass,trial1,dotProduct,coords,gE,Fin.sum_univ_succ]

variable {l : Levels} {U d : ℝ} {r : Box} {p : Plane}

theorem Matches.X_roof (h : Matches l U d)
    (hr : r.has U d) (ht : band18.vertices p r = true) : l.X ≤ p.eval U d := by
  have he := band18.at_box _ _ hr ht ![4*l.a,8*1,4*l.c]
  rw [bandS] at he
  have hg := h.eqS l.a 1 l.c
  simp only [mul_one,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] at hg
  have hl : 0 < ns l.a 1 l.c := sLen_pos l
  apply le_of_mul_le_mul_right _ hl
  unfold qs at he hg
  linarith

theorem Matches.Y_roof (h : Matches l U d)
    (hr : r.has U d) (ht : band66.vertices p r = true) : l.Y ≤ p.eval U d := by
  have he := band66.at_box _ _ hr ht ![12*l.p,16*1,4*l.r]
  rw [bandB] at he
  have hg := h.eqB l.p 1 l.r
  simp only [mul_one,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] at hg
  have hl : 0 < nb l.p 1 l.r := bLen_pos l
  apply le_of_mul_le_mul_right _ hl
  unfold qb at he hg
  linarith

theorem quad5 (A : RForm 5) (z : Five) :
    quad A z =
      z 0 * (A 0 0 * z 0 + A 0 1 * z 1 + A 0 2 * z 2 + A 0 3 * z 3 + A 0 4 * z 4) +
      z 1 * (A 1 0 * z 0 + A 1 1 * z 1 + A 1 2 * z 2 + A 1 3 * z 3 + A 1 4 * z 4) +
      z 2 * (A 2 0 * z 0 + A 2 1 * z 1 + A 2 2 * z 2 + A 2 3 * z 3 + A 2 4 * z 4) +
      z 3 * (A 3 0 * z 0 + A 3 1 * z 1 + A 3 2 * z 2 + A 3 3 * z 3 + A 3 4 * z 4) +
      z 4 * (A 4 0 * z 0 + A 4 1 * z 1 + A 4 2 * z 2 + A 4 3 * z 3 + A 4 4 * z 4) := by
  simp [quad,Fin.sum_univ_succ,add_assoc]

theorem cost0 (l : Levels) (U d : ℝ) :
    cost l U d trial0 = -935408 + 77608*U - 234692*d + 243404*(l.X+l.Y)/2 := by
  unfold cost
  erw [quad5]
  simp [coords,trial0,gE,Band.coe,band57,off]
  ring

theorem cost1 (l : Levels) (U d : ℝ) :
    cost l U d trial1 = -844376 + 60484*U - 214112*d + 226280*(l.X+l.Y)/2 := by
  unfold cost
  erw [quad5]
  simp [coords,trial1,gE,Band.coe,band57,off]
  ring

theorem Matches.cost0_bound (h : Matches l U d) (hr : half0.has U d) :
    cost l U d trial0 ≤ 41/1000 * mass trial0 := by
  have hx := h.X_roof hr xRoof0_ok
  have hy := h.Y_roof hr yRoof0_ok
  norm_num [Plane.eval,xRoof0,yRoof0] at hx hy
  rw [cost0,mass0]
  linarith

theorem Matches.cost1_bound (h : Matches l U d) (hr : half1.has U d) :
    cost l U d trial1 ≤ 41/1000 * mass trial1 := by
  have hx := h.X_roof hr xRoof1_ok
  have hy := h.Y_roof hr yRoof1_ok
  norm_num [Plane.eval,xRoof1,yRoof1] at hx hy
  rw [cost1,mass1]
  linarith

theorem split_box (h : box.has U d) : half0.has U d ∨ half1.has U d := by
  rcases le_total U (180/80) with w|w
  · exact Or.inl ⟨h.1,by norm_num [half0]; norm_num at w; exact w,h.2.2⟩
  · exact Or.inr ⟨by norm_num [half1]; norm_num at w; exact w,h.2⟩

end Local
end Plaquette
