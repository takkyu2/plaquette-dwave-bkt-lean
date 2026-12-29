module

public import Plaquette.Subspace
public import Plaquette.SharpTrial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Directed hopping sources in particle-hole coordinates for either
relative sign of two cells. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Local
open Tensor

def particle (a t : Bool) (i : Orb) := act1 t i *ᵥ state center a
def chart (a t : Bool) : ℤ := (if a then 4 else 2) + if t then -1 else 1

theorem particle_number (a t : Bool) (i : Orb) :
    electrons.mat *ᵥ particle a t i = (chart a t : ℝ) • particle a t i := by
  cases a <;> cases t
  · simpa [particle,act1,chart,state,show (2:ℝ)+1=3 by norm_num] using raise (s_charge center) i
  · simpa [particle,act1,chart,state,show (2:ℝ)-1=1 by norm_num] using lowerN (s_charge center) i
  · simpa [particle,act1,chart,state,show (4:ℝ)+1=5 by norm_num] using raise (b_charge center) i
  · simpa [particle,act1,chart,state,show (4:ℝ)-1=3 by norm_num] using lowerN (b_charge center) i

def directed (a b t u : Bool) : Two :=
  ∑ i, vecMulVec (particle a t i) (particle b u i)

def sent (p q : Bool) (v : Labels) : Two :=
  directed v.1 v.2 (!p) q - directed v.1 v.2 p (!q)

def parallel (v : Labels) := sent false false v
def opposite (v : Labels) := sent false true v

theorem across_sign (p q : Bool) (v : Labels) :
    sent p q v = polarity p • (if p = q then parallel v else opposite v) := by
  cases p <;> cases q <;> simp [parallel,opposite,sent,polarity]

theorem parallel_eq (v : Labels) : parallel v = kets center v := by
  rw [kets_eq,parallel,sent,source,sum_sub_distrib]
  rfl

theorem directed_left (a b t u : Bool) :
    electrons.mat * directed a b t u = (chart a t : ℝ) • directed a b t u := by
  simp only [directed,Matrix.mul_sum,mul_vecMulVec,particle_number,smul_vecMulVec,smul_sum]

theorem directed_tr (a b t u : Bool) :
    (directed a b t u)ᵀ = directed b a u t := by
  simp only [directed,transpose_sum,transpose_vecMulVec]

theorem directed_orth (a b t u : Bool) :
    br (directed a b (!t) u) (directed a b t (!u)) = 0 := by
  apply left_orth (directed_left _ _ _ _) (directed_left _ _ _ _)
  cases a <;> cases t <;> norm_num [chart]

theorem sent_norm (p q : Bool) (v : Labels) :
    br (sent p q v) (sent p q v) =
      br (directed v.1 v.2 (!p) q) (directed v.1 v.2 (!p) q) +
      br (directed v.1 v.2 p (!q)) (directed v.1 v.2 p (!q)) := by
  rw [sent,br_sub,sub_br,sub_br,directed_orth,br_comm (directed v.1 v.2 p (!q))
    (directed v.1 v.2 (!p) q),directed_orth]
  ring

theorem particle_orth {i : Fock Orb} (hi : level exactSym i < edgeGap) (a t : Bool) (k : Orb) :
    mode exactSym i ⬝ᵥ particle a t k = 0 := by
  refine center_matches.orth_sector (mode_eigen exactSym i) ?_ (particle_number a t k) ?_
  · cases a <;> cases t <;> decide
  · rw [ground_or_above _ hi]
    cases a <;> cases t <;> norm_num [chart,floorGap]

theorem outside_three {i : Fock Orb} (hi : level exactSym i < 0.7)
    {a t : Bool} (ha : a ≠ t) (k : Orb) :
    mode exactSym i ⬝ᵥ particle a t k = 0 := by
  refine center_matches.orth_sector (mode_eigen exactSym i) ?_ (particle_number a t k) ?_
  · cases a <;> cases t <;> decide
  · cases a <;> cases t <;> first | contradiction | norm_num [chart,floorGap]; linarith

theorem directed_band (a b t u : Bool) :
    Above exactSym (directed a b t u) (edgeGap+edgeGap) := by
  intro i j h
  rw [directed,fourier_apply,sum_br]
  refine sum_eq_zero fun k _ => ?_
  rw [br_tensor]
  by_cases hi : level exactSym i < edgeGap
  · rw [particle_orth hi,zero_mul]
  · have hj : level exactSym j < edgeGap := by unfold omega at h; linarith
    rw [particle_orth hj,mul_zero]

theorem sent_band (p q : Bool) (v : Labels) :
    Above exactSym (sent p q v) (edgeGap+edgeGap) :=
  above_sub (directed_band _ _ _ _) (directed_band _ _ _ _)

theorem directed_high {a b t u : Bool} (h : a ≠ t ∨ b ≠ u) :
    Above exactSym (directed a b t u) 0.7 := by
  intro i j hm
  have hp : level exactSym i < 0.7 := by unfold omega at hm; linarith [center_matches.nonneg j]
  have hq : level exactSym j < 0.7 := by unfold omega at hm; linarith [center_matches.nonneg i]
  rw [directed,fourier_apply,sum_br]
  refine sum_eq_zero fun k _ => ?_
  rw [br_tensor]
  rcases h with ha|hb
  · rw [outside_three hp ha,zero_mul]
  · rw [outside_three hq hb,mul_zero]

theorem stronger_J : J center 2 tuned < 85 := by
  have hp := (sent_band false false (false,true)).bound (by norm_num [edgeGap])
  change _ * resol _ (parallel _) (parallel _) ≤ br (parallel _) (parallel _) at hp
  simp only [parallel_eq,kets_eq,state,Bool.false_eq_true,ite_true,ite_false,edgeGap] at hp
  have he : B24 center 2 tuned < 42.5 := by
    have hl := tuneSB.2
    unfold B24 srcSB at *
    linarith
  unfold J
  linarith [(split_resol center 2 tuned).1,(split_resol center 2 tuned).2,
    center_matches.boundMinus.1]

end Local
end Plaquette
