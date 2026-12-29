module

public import Plaquette.MolDuoResolve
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
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Kronecker

variable {l : Levels} {d U : ℝ}

variable {M : Tag J → Rep κ} {i j : Tag J} {A B : Op Orb} {X Y : Sq κ}

namespace Duo
variable {L R D F : Rep κ} {v w : Labels} {g β b γ : ℝ}

theorem kets_cost (h : Matches l U d) (o : Bool) (i : Labels) :
    resol (sym l U d) (kets l o i) (kets l o i) ≤ 45 := by
  rw [← h.first,← h.second]
  change Seven.Prism.weave (Seven.Prism.clean_of l.data.u) (sUnit l) (bUnit l) o i.1 i.2 i.1 i.2 ≤ _
  rw [Seven.Prism.exact_table l.data.u,ite_eq_left (And.intro rfl rfl)]
  split <;> exact (le_abs_self _).trans (scalar_cost l o _)

theorem virtual_cost (h : Matches l U d) (o : Bool) (v : Labels) :
    br (green (sym l U d) (kets l o v)) (green (sym l U d) (kets l o v)) ≤ 10000 := by
  let X := kets l o v
  let ha := sym l U d
  have he : br (green ha X) (green ha X) ≤ 50 * resol ha X X := by
    rw [resol,parseval ha,parseval ha,Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro j _
    rw [fourier_green]
    rcases lt_or_ge (omega ha i j) 0.0232 with hm|hm
    · simp [X,(h.kets_high o v) i j hm]
    · have ho : 0 < omega ha i j := by linarith
      field_simp
      nlinarith only [mul_nonneg (sq_nonneg (fourier ha X i j))
        (show 0 ≤ 50*(omega ha i j)-1 by linarith)]
  exact he.trans (by unfold X ha;linarith only [kets_cost h o v])

theorem spot (L : Rep κ) (l : Levels) (a : Bool) : ‖L.atSite (peg l a a)‖ ≤ 1 := by
  apply short
  apply L.proj
  refine ⟨transpose_vecMulVec _ _,?_⟩
  rw [peg,vecMulVec_mul_vecMulVec,norm_state,ite_eq_left rfl,one_smul]

theorem move_cost (h : Apart L R) (hl : Matches l U d) : ‖move2 L R l U d‖ ≤ 400 := by
  have he (v : Labels) : ‖pin l L R v (green (sym l U d) (kets l (between L R) v))‖ ≤ 100 := by
    let X := green (sym l U d) (kets l (between L R) v)
    have hh := gram_norm (pin l L R v X)
    rw [pin_gram _ _ _ h,norm_smul,Real.norm_eq_abs,abs_of_nonneg (br_nonneg _)] at hh
    have hl : br X X * ‖row2 l L R v v‖ ≤ 10000*(1*1) :=
      mul_le_mul (virtual_cost hl (between L R) v) (product_le (spot L l v.1) (spot R l v.2))
        (norm_nonneg _) (by norm_num)
    change ‖pin l L R v X‖ ≤ 100
    nlinarith
  exact (sum_norm he).trans (by norm_num [Labels])

end Duo

end Cellar
end Mol
end Plaquette
