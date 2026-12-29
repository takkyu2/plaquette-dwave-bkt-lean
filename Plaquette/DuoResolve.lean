module

public import Plaquette.DuoPin
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Exact local inverse on hopping columns in any electronic representation. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Kronecker

open Local
variable {l : Levels} {d U : ℝ}

variable {M : Tag J → Rep κ} {i j : Tag J} {A B : Op Orb} {X Y : Sq κ}

namespace Duo
variable {L R D F : Rep κ} {v w : Labels} {g β b γ : ℝ}

def move2 (L R : Rep κ) (l : Levels) (U d : ℝ) :=
  ∑ i, pin l L R i (green (sym l U d) (kets l i))

def push (L R : Rep κ) (l : Levels) : Sq Labels →ₗ[ℝ] Sq κ where
  toFun X := ∑ i, ∑ j, X i j • row2 l L R i j
  map_add' := by intros; simp only [Matrix.add_apply,add_smul,sum_add_distrib]
  map_smul' := by
    intros; simp only [Matrix.smul_apply,smul_eq_mul,mul_smul,smul_sum,RingHom.id_apply]

theorem push_sum (L R : Rep κ) (l : Levels) (X : Sq Labels) :
    push L R l X = ∑ i, ∑ j, X i j • row2 l L R i j := rfl

abbrev hop2 (L R : Rep κ) := beam L R false false

theorem inverse₂ (X : Two) :
    joint (base l U d) (green (sym l U d) (green (sym l U d) X)) = green (sym l U d) X := by
  apply fourier_inj (sym l U d)
  ext i j
  rw [fourier_joint,fourier_green,fourier_green]
  by_cases he : omega (sym l U d) i j = 0
  · simp [he]
  exact mul_div_cancel₀ _ he

variable (h : Apart L R)
include h

theorem shaft_pin (l : Levels) (v : Labels) (i : Orb) (t u : Bool) :
    shaft L R i t u * row2 l L R v v = pin l L R v
      (vecMulVec (act1 t i *ᵥ Local.state l v.1) (act1 u i *ᵥ Local.state l v.2)) := by
  have he (s : Bool) (a : Bool) : entry l a (act1 s i *ᵥ Local.state l a) = act1 s i * peg l a a :=
    (mul_vecMulVec ..).symm
  rw [pin_pure,he,he,map_mul,map_mul,shaft,row2,Matrix.mul_assoc,
    ← Matrix.mul_assoc (R.atSite _),(h.left (peg_even l _ _) _).symm.eq,
    Matrix.mul_assoc (L.atSite _) (R.atSite _),Matrix.mul_assoc]

theorem columns (l : Levels) :
    hop2 L R * bed2 L R l = ∑ v, pin l L R v (kets l v) := by
  rw [bed2_eq,Matrix.mul_sum]
  apply sum_congr rfl
  intro v _
  simp only [hop2,beam,Matrix.sum_mul,Matrix.sub_mul,shaft_pin h,kets_eq,Local.source,
    map_sub,map_sum]
  rfl

theorem move_bed (l : Levels) (U d : ℝ) : move2 L R l U d * bed2 L R l = move2 L R l U d := by
  simp only [move2,Matrix.sum_mul,pin_bed _ _ h]

theorem move_eq (hl : Matches l U d) : sum2 L R l U d * move2 L R l U d =
    hop2 L R * bed2 L R l := by
  rw [move2,Matrix.mul_sum,columns h]
  exact sum_congr rfl fun i _ => by
    rw [pin_inter _ _ h,(hl.kets_high i).solve (by norm_num [gap])]

theorem move_range (l : Levels) (U d : ℝ) : ∃ Y, sum2 L R l U d * Y = move2 L R l U d := by
  refine ⟨∑ i, pin l L R i (green (sym l U d) (green (sym l U d) (kets l i))),?_⟩
  rw [move2,Matrix.mul_sum]
  exact sum_congr rfl fun i _ => by rw [pin_inter _ _ h,inverse₂]

theorem move_exchange (hl : Matches l U d) :
    bed2 L R l * hop2 L R * move2 L R l U d =
      -push L R l (spinLink (Local.constant l U d) (Local.J l U d) (anis l U d) (Local.bias l U d)) := by
  have he : bed2 L R l * hop2 L R = (∑ v, pin l L R v (kets l v))ᵀ := by
    rw [← columns h,transpose_mul,(bed_ok h l).symm.eq,(beam_sym _ _ h).eq]
  rw [he,← hl.K_spin,push_sum,transpose_sum,Finset.sum_mul,← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [move2,Finset.mul_sum,← sum_neg_distrib]
  exact sum_congr rfl fun j _ => by rw [pin_gram _ _ _ h,Kmat_eq,neg_smul,neg_neg];rfl

end Duo

end Cellar
end Plaquette
