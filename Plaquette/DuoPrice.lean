module

public import Plaquette.DuoResolve
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform control of the actual first commutator generator, including all virtual states. -/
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

theorem kets_cost (h : Matches l U d) (i : Labels) : br (kets l i) (kets l i) ≤ 4 := by
  rw [kets_eq]
  have hs := sLen_pos l
  have hb := bLen_pos l
  have hh : br (srcSB l) (srcSB l) ≤ 4 := by
    rw [sb_norm]
    have hp : 0 ≤ pitchS l := by linarith [h.pitch.1]
    have hq : 0 ≤ pitchB l := by linarith [h.pitch.2.2.1]
    exact sub_le_self _ (by positivity)
  rcases i with ⟨a,b⟩
  cases a <;> cases b
  · change br (srcSS l) (srcSS l) ≤ 4
    rw [ss_norm]; exact (sub_le_self _ (by positivity)).trans (by norm_num)
  · exact hh
  · change br (Local.source (bUnit l) (sUnit l)) (Local.source (bUnit l) (sUnit l)) ≤ 4
    rw [source_swap (sUnit l),← neg_one_smul ℝ (Local.source _ _)ᵀ,smul_br,br_smul,br_swap,
      neg_one_mul,neg_one_mul,neg_neg]
    exact hh
  change br (srcBB l) (srcBB l) ≤ 4
  rw [bb_norm];exact sub_le_self _ (by positivity)

theorem virtual_cost (h : Matches l U d) (v : Labels) :
    br (green (sym l U d) (kets l v)) (green (sym l U d) (kets l v)) ≤ 10000 := by
  let X := kets l v
  let ha := sym l U d
  have he : br (green ha X) (green ha X) ≤ 2500 * br X X := by
    rw [parseval ha,parseval ha,Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro j _
    rw [fourier_green]
    rcases lt_or_ge (omega ha i j) (gap+gap) with hm|hm
    · simp [X,(h.kets_high v) i j hm]
    · unfold gap at hm
      have ho : 0 < omega ha i j := by linarith
      rw [div_mul_div_comm,div_le_iff₀ (mul_pos ho ho)]
      linarith only [mul_nonneg (sq_nonneg (fourier ha X i j))
        (show 0 ≤ 2500*(omega ha i j)^2-1 by nlinarith)]
  exact he.trans (by unfold X; linarith [kets_cost h v])

theorem spot (L : Rep κ) (l : Levels) (a : Bool) : ‖L.atSite (peg l a a)‖ ≤ 1 := by
  apply short
  apply L.proj
  refine ⟨transpose_vecMulVec _ _,?_⟩
  rw [peg,vecMulVec_mul_vecMulVec,norm_state,ite_eq_left rfl,one_smul]

theorem move_cost (h : Apart L R) (hl : Matches l U d) : ‖move2 L R l U d‖ ≤ 400 := by
  have he (v : Labels) : ‖pin l L R v (green (sym l U d) (kets l v))‖ ≤ 100 := by
    let X := green (sym l U d) (kets l v)
    have hh := gram_norm (pin l L R v X)
    rw [pin_gram _ _ _ h,norm_smul,Real.norm_eq_abs,abs_of_nonneg (br_nonneg _)] at hh
    have hl : br X X * ‖row2 l L R v v‖ ≤ 10000*(1*1) :=
      mul_le_mul (virtual_cost hl v) (product_le (spot L l v.1) (spot R l v.2))
        (norm_nonneg _) (by norm_num)
    change ‖pin l L R v X‖ ≤ 100
    nlinarith
  exact (sum_norm he).trans (by norm_num [Labels])

end Duo

end Cellar
end Plaquette
