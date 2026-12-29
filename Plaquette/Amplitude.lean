module

public import Plaquette.ELine
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The two source covectors in the E representation. They carry
opposite transformation laws for spin and orbital exchange. -/

@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Local
open Sparse Tensor

def polarity (s : Bool) : ℝ := if s then -1 else 1

def aS (l : Levels) (z : Five) :=
  (Real.sqrt (4*sLen l))⁻¹ *
    (z 0 + l.c*z 1 + ((2*l.a+l.c)/3)*z 2 + z 3 + ((l.c-l.a)/3)*z 4)

def aB (l : Levels) (z : Five) :=
  (Real.sqrt (4*bLen l))⁻¹ * (l.p*z 0 + z 1 + z 2 + l.r*z 3)

theorem aS_scale (l : Levels) (z : Five) (t : ℝ) : aS l (t • z) = t * aS l z := by
  simp only [aS,Pi.smul_apply,smul_eq_mul]
  ring

theorem aB_scale (l : Levels) (z : Five) (t : ℝ) : aB l (t • z) = t * aB l z := by
  simp only [aB,Pi.smul_apply,smul_eq_mul]
  ring

@[simp] theorem aS_zero (l : Levels) : aS l 0 = 0 := by simp [aS]
@[simp] theorem aB_zero (l : Levels) : aB l 0 = 0 := by simp [aB]

theorem eS (l : Levels) (x : Vec) (s a : Bool) :
    component (kE a) (S l x s) = polarity s * aS l (profile x s a) := by
  rw [S,sUnit,emit_scale,sVec,represented (eS_ok s a)]
  have h (z : Five) :
      (Real.sqrt (4*sLen l))⁻¹ *
      ((l.a * (∑ i, (fromS s 0 i:ℝ) * z i) + (∑ i, (fromS s 1 i:ℝ) * z i) +
      l.c * (∑ i, (fromS s 2 i:ℝ) * z i))/3) = polarity s * aS l z := by
    cases s <;> norm_num [fromS,polarity,aS,Fin.sum_univ_succ] <;> ring_nf
    simp
  exact h (profile x s a)

theorem eB (l : Levels) (x : Vec) (s a : Bool) :
    component (kE a) (B l x s) = -aB l (profile x (!s) (!a)) := by
  have e := eB_ok (!s) (!a)
  rw [Bool.not_not,Bool.not_not] at e
  rw [B,bUnit,emit_scale,bVec,represented e]
  have h (z : Five) :
      (Real.sqrt (4*bLen l))⁻¹ *
      ((l.p * (∑ i, (fromB 0 i:ℝ) * z i) + (∑ i, (fromB 1 i:ℝ) * z i) +
      l.r * (∑ i, (fromB 2 i:ℝ) * z i))/3) = -aB l z := by
    simp [fromB,aB,Fin.sum_univ_succ]
    ring
  exact h (profile x (!s) (!a))

def dark (l : Levels) (x : Vec) : Prop :=
  ∀ s, component k0 (S l x s) = 0 ∧ component kπ (B l x s) = 0

def mid (l : Levels) := ∑ i, ud i (sUnit l) (bUnit l)
def side (l : Levels) := ∑ i, du i (sUnit l) (bUnit l)

theorem split_source (l : Levels) : source (sUnit l) (bUnit l) = side l - mid l := by
  rw [source,sum_sub_distrib,side,mid]

theorem middle_sum (l : Levels) (x y : Vec) :
    br (vecMulVec x y) (mid l) = ∑ s, ∑ i, S l x s i * B l y s i := by
  simp only [mid,sum_br,ud,br_tensor]
  rw [← spin_sum,Finset.sum_add_distrib,Fintype.sum_bool,add_comm]
  rfl

theorem middle_eval {l : Levels} {x y : Vec} (hx : dark l x) (hy : dark l y) :
    br (vecMulVec x y) (mid l) = ∑ s, ∑ a,
      -polarity s * aS l (profile x s a) * aB l (profile y (!s) (!a)) / 2 := by
  rw [middle_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [waves,(hx s).1,(hy s).2,eS,eB,eS,eB,Fintype.sum_bool]
  ring

variable {l : Levels} {U d e f : ℝ} {x y : Vec}

theorem Matches.dark (h : Matches l U d) (he : base l U d *ᵥ x = e • x)
    (hp : e < peak) : dark l x := fun s => ⟨h.k0 he hp s,h.kπ he hp s⟩

theorem Matches.cancel (h : Matches l U d)
    (he : base l U d *ᵥ x = e • x) (hp : e < peak)
    (hf : base l U d *ᵥ y = f • y) (hq : f < peak) (s a : Bool) :
    aS l (profile x s a) * aB l (profile y (!s) (!a)) =
    aS l (profile y (!s) (!a)) * aB l (profile x s a) := by
  rcases h.profiles he hp hf hq s a (!s) (!a) with hz|⟨t,ht⟩
  · simp [hz]
  · rw [ht,aS_scale,aB_scale]; ring

theorem Matches.cancel_sum (h : Matches l U d)
    (he : base l U d *ᵥ x = e • x) (hp : e < peak)
    (hf : base l U d *ᵥ y = f • y) (hq : f < peak) :
    br (vecMulVec x y) (mid l) + br (vecMulVec y x) (mid l) = 0 := by
  rw [middle_eval (h.dark he hp) (h.dark hf hq),middle_eval (h.dark hf hq) (h.dark he hp)]
  have ee := h.cancel he hp hf hq
  have u := ee false false
  have v := ee false true
  have w := ee true false
  have z := ee true true
  simp only [Fintype.sum_bool,polarity,ite_true,Bool.false_eq_true,ite_false,
    Bool.not_false,Bool.not_true] at u v w z ⊢
  linarith only [u,v,w,z]

theorem Matches.aboveMid (h : Matches l U d) :
    Above (sym l U d) (mid l + (mid l)ᵀ) peak := by
  intro i j hm
  unfold omega at hm
  rw [fourier_apply,add_br,← br_move,transpose_vecMulVec]
  exact h.cancel_sum (mode_eigen _ _) (by linarith [h.nonneg j])
    (mode_eigen _ _) (by linarith [h.nonneg i])

theorem Matches.aboveSide (h : Matches l U d) : Above (sym l U d) (side l) peak :=
  above_sum fun i => (h.sb i).weaken (by norm_num [peak])

theorem Matches.aboveMinus (h : Matches l U d) :
    Above (sym l U d) (source (sUnit l) (bUnit l) + (source (sUnit l) (bUnit l))ᵀ) peak := by
  rw [split_source,transpose_sub,sub_add_sub_comm]
  exact above_sub (h.aboveSide.add h.aboveSide.transpose) h.aboveMid

end Local
end Plaquette
