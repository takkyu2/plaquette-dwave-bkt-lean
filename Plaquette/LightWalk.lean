module

public import Plaquette.LightSecond
public import Plaquette.LightRing
public import Plaquette.PlateGrid
public import Plaquette.CubeGrid
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The square-grid moment dominates the cubic one by averaging over coordinate planes. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
namespace Light
open Filter Topology Real

open scoped ComplexConjugate
set_option synthInstance.maxSize 4096
variable {n d : ℕ}

theorem square_walk {j : ℕ} (hj : 2*j ≤ d) :
    ∑ k : Grid 2 d, speed k^(2*j) = Fintype.card (Grid 2 d) * u j^2 := by
  rw [Sheet.board_sum]
  have he (a b : Cycle d) : speed ![a,b] = (C a + C b)/2 := by simp [speed,Fin.sum_univ_two]
  simp only [he,ring_average hj]
  simp [Grid,sq]

theorem triple_average (x y z : ℝ) (j : ℕ) :
    ((x+y+z)/3)^(2*j) ≤
      (((x+y)/2)^(2*j) + ((x+z)/2)^(2*j) + ((y+z)/2)^(2*j))/3 := by
  simp only [pow_mul]
  let p : Fin 3 → ℝ := ![((x+y)/2)^2,((x+z)/2)^2,((y+z)/2)^2]
  have hp (i : Fin 3) : p i ∈ Set.Ici (0:ℝ) := by
    change 0 ≤ p i
    fin_cases i <;> simp [p] <;> positivity
  have ht := (convexOn_pow (𝕜 := ℝ) j).map_sum_le (p:=p) (t:=univ)
    (w:=fun _ => 1/3) (fun _ _ => by norm_num)
    (by norm_num [Fin.sum_univ_succ]) (fun i _ => hp i)
  simp [Fin.sum_univ_succ,p,smul_eq_mul] at ht
  refine le_trans (pow_le_pow_left₀ (sq_nonneg _) ?_ j) (ht.trans_eq (by ring))
  nlinarith only [sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z)]

theorem cubic_walk {j : ℕ} (hj : 2*j ≤ d) :
    ∑ k : Grid 3 d, speed k^(2*j) ≤ Fintype.card (Grid 3 d) * u j^2 := by
  let P (x y : Cycle d) := ((C x+C y)/2)^(2*j)
  have he (x y z : Cycle d) :
      3*speed ![x,y,z]^(2*j) ≤ P x y + P x z + P y z := by
    have hh : speed ![x,y,z] = (C x+C y+C z)/3 := by simp [speed,Fin.sum_univ_succ,add_assoc]
    rw [hh]
    unfold P
    linarith only [triple_average (C x) (C y) (C z) j]
  have ht := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ =>
    sum_le_sum (s:=univ) fun z _ => he x y z
  have hr : ∑ x, ∑ y, P x y =
      Fintype.card (Cycle d) * (Fintype.card (Cycle d):ℝ) * u j^2 := ring_average hj
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,hr] at ht
  rw [Flow.cube_sum,← Fintype.card_congr (Flow.triple d)]
  simp only [Fintype.card_prod,Nat.cast_mul]
  linarith only [ht]

theorem even_walk (hn : 2 ≤ n) (hu : n ≤ 3) {j : ℕ} (hj : 2*j ≤ d) :
    ∑ k : Grid n d, speed k^(2*j) ≤ Fintype.card (Grid n d) * u j^2 := by
  rcases (show n = 2 ∨ n = 3 by omega) with rfl|rfl
  · exact (square_walk hj).le
  exact cubic_walk hj


end Light
end Crystal
end Plaquette
