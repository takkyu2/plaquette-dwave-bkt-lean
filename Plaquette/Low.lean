module

public import Plaquette.Roots
public import Plaquette.Tables
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Orthogonal-complement bounds in the two low bands. The expressions
below use one fourth of the Fock-space squared norms. -/

@[expose] public section
noncomputable section

namespace Plaquette
namespace Local

def ns (a b c : ℝ) := a^2+2*b^2+c^2
def nb (a b c : ℝ) := 3*a^2+4*b^2+c^2

def qs (U d X a b c : ℝ) :=
  X*ns a b c + U*a^2 - 8*b*(a+c) - 4*d*(a*c+b^2)

def qb (U Y a b c : ℝ) :=
  Y*nb a b c + U*(4*b^2 + 2*c^2) - 24*a*b - 8*b*c

def ls (l : Levels) (a b c : ℝ) := l.a*a + 2*b + l.c*c
def lb (l : Levels) (a b c : ℝ) := 3*l.p*a + 4*b + l.r*c

def sLen (l : Levels) := ns l.a 1 l.c
def bLen (l : Levels) := nb l.p 1 l.r

variable {l : Levels} {U d : ℝ}

theorem sLen_pos (l : Levels) : 0 < sLen l := by unfold sLen ns; positivity
theorem bLen_pos (l : Levels) : 0 < bLen l := by unfold bLen nb; positivity

namespace Matches

theorem eqS (h : Matches l U d) (a b c : ℝ) :
    qs U d l.X a b c = (l.X + U)*(a-l.a*b)^2 - 4*d*(a-l.a*b)*(c-l.c*b) +
      l.X*(c-l.c*b)^2 := by
  unfold qs ns
  linear_combination (2*a*b-b^2*l.a)*h.s0 + (2*b^2)*h.s1 + (2*c*b-b^2*l.c)*h.s2

theorem eqB (h : Matches l U d) (a b c : ℝ) :
    qb U l.Y a b c =
      3*l.Y*(a-l.p*b)^2 + (l.Y+2*U)*(c-l.r*b)^2 := by
  unfold qb nb
  linear_combination (3*(2*a*b-b^2*l.p))*h.b0 + (4*b^2)*h.b1 + (2*c*b-b^2*l.r)*h.b2

theorem gapS (h : Matches l U d) (a b c : ℝ) :
    ns a b c - ls l a b c ^ 2 / sLen l ≤ qs U d l.X a b c := by
  obtain ⟨hu,_,hd,hD⟩ := (box_eq U d).mp h.parameters
  have aux (v w : ℝ) : v^2+w^2 ≤ (l.X + U)*v^2 - 4*d*v*w + l.X*w^2 := by
    linarith [mul_nonneg (show 0 ≤ l.X+U-3 by linarith [h.xlo]) (sq_nonneg v),
      mul_nonneg (show 0 ≤ l.X-3 by linarith [h.xlo]) (sq_nonneg w),
      mul_nonneg (show 0 ≤ 1-d by linarith) (sq_nonneg (v+w)),
      mul_nonneg (show 0 ≤ 1+d by linarith) (sq_nonneg (v-w))]
  rw [h.eqS]
  refine le_trans ?_ (aux _ _)
  have hl := sLen_pos l
  have he := sq_nonneg (ls l a b c - b*sLen l)
  field_simp
  unfold sLen ns ls at *
  linarith

theorem gapB (h : Matches l U d) (a b c : ℝ) :
    nb a b c - lb l a b c ^ 2 / bLen l ≤ qb U l.Y a b c := by
  have hu := ((box_eq _ _).mp h.parameters).1
  have aux (v w : ℝ) : 3*v^2+w^2 ≤ 3*l.Y*v^2 + (l.Y+2*U)*w^2 := by
    linarith [mul_nonneg (show 0 ≤ l.Y-1 by linarith [h.ylo]) (sq_nonneg v),
      mul_nonneg (show 0 ≤ l.Y+2*U-1 by linarith [h.ylo]) (sq_nonneg w)]
  rw [h.eqB]
  refine le_trans ?_ (aux _ _)
  have hl := bLen_pos l
  have he := sq_nonneg (lb l a b c - b*bLen l)
  field_simp
  unfold bLen nb lb at *
  linarith

theorem posS (h : Matches l U d) (a b c : ℝ) : 0 ≤ qs U d l.X a b c := by
  obtain ⟨hu,_,hd,hD⟩ := (box_eq U d).mp h.parameters
  have aux (v w : ℝ) : 0 ≤ (l.X + U)*v^2 - 4*d*v*w + l.X*w^2 := by
    linarith [mul_nonneg (show 0 ≤ l.X+U-2 by linarith [h.xlo]) (sq_nonneg v),
      mul_nonneg (show 0 ≤ l.X-2 by linarith [h.xlo]) (sq_nonneg w),
      mul_nonneg (show 0 ≤ 1-d by linarith) (sq_nonneg (v+w)),
      mul_nonneg (show 0 ≤ 1+d by linarith) (sq_nonneg (v-w))]
  rw [h.eqS]
  exact aux _ _

theorem posB (h : Matches l U d) (a b c : ℝ) : 0 ≤ qb U l.Y a b c := by
  have h₁ := ((box_eq _ _).mp h.parameters).1
  have h₂ := h.ylo
  rw [h.eqB]
  positivity

end Matches

theorem quad3 (A : RForm 3) (z : Fin 3 → ℝ) :
    quad A z = z 0 * (A 0 0 * z 0 + A 0 1 * z 1 + A 0 2 * z 2)
      + z 1 * (A 1 0 * z 0 + A 1 1 * z 1 + A 1 2 * z 2)
      + z 2 * (A 2 0 * z 0 + A 2 1 * z 1 + A 2 2 * z 2) := by
  simp [quad,Fin.sum_univ_succ,add_assoc]

theorem bandS (p : Plane) (U d a b c : ℝ) :
    quad (band18.raw p U d) ![4*a,8*b,4*c] = 576 * qs U d (p.eval U d) a b c := by
  erw [quad3]
  simp [Band.raw,band18,qs,ns]
  ring

theorem bandB (p : Plane) (U d a b c : ℝ) :
    quad (band66.raw p U d) ![12*a,16*b,4*c] = 576 * qb U (p.eval U d) a b c := by
  erw [quad3]
  simp [Band.raw,band66,qb,nb]
  ring

def xTop : Plane := ⟨32,-1,16,8⟩
def yTop : Plane := ⟨8,-1,0,2⟩

theorem x_test : band18.vertices xTop box = true := by decide +kernel
theorem y_test : band66.vertices yTop box = true := by decide +kernel

theorem Matches.X_top (h : Matches l U d) : l.X ≤ xTop.eval U d := by
  have he := band18.at_box _ _ h.parameters x_test ![4*l.a,8*1,4*l.c]
  rw [bandS] at he
  have hg := h.eqS l.a 1 l.c
  simp only [mul_one,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] at hg
  have hl : 0 < ns l.a 1 l.c := sLen_pos l
  apply le_of_mul_le_mul_right _ hl
  unfold qs at he hg
  linarith

theorem Matches.Y_top (h : Matches l U d) : l.Y ≤ yTop.eval U d := by
  have he := band66.at_box _ _ h.parameters y_test ![12*l.p,16*1,4*l.r]
  rw [bandB] at he
  have hg := h.eqB l.p 1 l.r
  simp only [mul_one,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] at hg
  have hl : 0 < nb l.p 1 l.r := bLen_pos l
  apply le_of_mul_le_mul_right _ hl
  unfold qb at he hg
  linarith

end Local
end Plaquette
