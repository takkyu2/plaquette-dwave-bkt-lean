module

public import Plaquette.Hop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One hop leaves the degenerate space. The 1+5 intermediate channel
has a higher threshold than the low 3+3 channel. -/

@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Local
open Tensor

variable {l : Levels} {U d c : ℝ} {x y : Vec} {n m : ℤ}
variable (h : Matches l U d)

def edge (n : ℤ) : ℝ := (floorGap n:ℝ)/1000

theorem edge1 : edge 1 = 3/2 := by norm_num [edge,floorGap]
theorem edge3 : edge 3 = gap := by norm_num [edge,floorGap,gap]
theorem edge5 : edge 5 = 19/25 := by norm_num [edge,floorGap]

theorem above_sum {X : Orb → Two} (hs : ∀ i, Above (sym l U d) (X i) c) :
    Above (sym l U d) (∑ i, X i) c := by
  intro i j e
  rw [fourier_apply,sum_br]
  exact sum_eq_zero fun k _ => by rw [← fourier_apply,hs k i j e]

theorem above_sub {X Y : Two} (hx : Above (sym l U d) X c) (hy : Above (sym l U d) Y c) :
    Above (sym l U d) (X-Y) c := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hx.add (hy.smul (-1))

include h

theorem rank_above (hn : n ≠ 2 ∧ n ≠ 4) (hm : m ≠ 2 ∧ m ≠ 4)
    (hx : electrons.mat *ᵥ x = (n:ℝ) • x) (hy : electrons.mat *ᵥ y = (m:ℝ) • y) :
    Above (sym l U d) (vecMulVec x y) (edge n + edge m) := by
  intro i j he
  rw [fourier_apply,br_tensor]
  by_cases ht : level (sym l U d) i < edge n
  · rw [h.orth_sector (mode_eigen _ _) hn hx ht,zero_mul]
  · have hh : level (sym l U d) j < edge m := by unfold omega at he; linarith
    rw [h.orth_sector (mode_eigen _ _) hm hy hh,mul_zero]

theorem Matches.ss (i : Orb) :
    Above (sym l U d) (du i (sUnit l) (sUnit l)) (3/2+gap) := by
  rw [← edge1,← edge3]
  exact rank_above h (by decide) (by decide)
    (by simpa only [show (2:ℝ)-1=1 by norm_num,Int.cast_one] using lowerN (s_charge l) i)
    (by simpa only [show (2:ℝ)+1=3 by norm_num,Int.cast_ofNat] using raise (s_charge l) i)

theorem Matches.bb (i : Orb) :
    Above (sym l U d) (du i (bUnit l) (bUnit l)) (gap+19/25) := by
  rw [← edge3,← edge5]
  exact rank_above h (by decide) (by decide)
    (by simpa only [show (4:ℝ)-1=3 by norm_num,Int.cast_ofNat] using lowerN (b_charge l) i)
    (by simpa only [show (4:ℝ)+1=5 by norm_num,Int.cast_ofNat] using raise (b_charge l) i)

theorem Matches.sb (i : Orb) :
    Above (sym l U d) (du i (sUnit l) (bUnit l)) (3/2+19/25) := by
  rw [← edge1,← edge5]
  exact rank_above h (by decide) (by decide)
    (by simpa only [show (2:ℝ)-1=1 by norm_num,Int.cast_one] using lowerN (s_charge l) i)
    (by simpa only [show (4:ℝ)+1=5 by norm_num,Int.cast_ofNat] using raise (b_charge l) i)

theorem Matches.bs (i : Orb) :
    Above (sym l U d) (du i (bUnit l) (sUnit l)) (gap+gap) := by
  rw [← edge3]
  exact rank_above h (by decide) (by decide)
    (by simpa only [show (4:ℝ)-1=3 by norm_num,Int.cast_ofNat] using lowerN (b_charge l) i)
    (by simpa only [show (2:ℝ)+1=3 by norm_num,Int.cast_ofNat] using raise (s_charge l) i)

omit h in
theorem ud_above (i : Orb) (hh : Above (sym l U d) (du i x y) c) :
    Above (sym l U d) (ud i y x) c := by
  simpa only [ud,du,transpose_vecMulVec] using hh.transpose

theorem Matches.aboveSS :
    Above (sym l U d) (source (sUnit l) (sUnit l)) (3/2+gap) :=
  above_sum fun i => above_sub (h.ss i) (ud_above i (h.ss i))

theorem Matches.aboveBB :
    Above (sym l U d) (source (bUnit l) (bUnit l)) (gap+19/25) :=
  above_sum fun i => above_sub (h.bb i) (ud_above i (h.bb i))

theorem Matches.aboveSB :
    Above (sym l U d) (source (sUnit l) (bUnit l)) (gap+gap) :=
  above_sum fun i => above_sub ((h.sb i).weaken (by norm_num [gap])) (ud_above i (h.bs i))

theorem Matches.aboveBS :
    Above (sym l U d) (source (bUnit l) (sUnit l)) (gap+gap) :=
  above_sum fun i => above_sub (h.bs i) (ud_above i ((h.sb i).weaken (by norm_num [gap])))

end Local
end Plaquette
