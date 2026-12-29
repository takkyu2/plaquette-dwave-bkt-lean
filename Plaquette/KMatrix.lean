module

public import Plaquette.Doublet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The four by four matrix of the physical operator -PTGTP. -/

@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Local
open Tensor

def count (a : Bool) : ℝ := if a then 4 else 2
def total (i : Labels) := count i.1 + count i.2
def kets (l : Levels) (i : Labels) := transfer (basis l i)

def K (l : Levels) (U d : ℝ) (X : Two) :=
  -(P l (transfer (G l U d (transfer (P l X)))))

def Kmat (l : Levels) (U d : ℝ) : Sq Labels :=
  Matrix.of fun i j => br (basis l i) (K l U d (basis l j))

theorem number_ket (l : Levels) (a : Bool) :
    electrons.mat *ᵥ state l a = count a • state l a := by
  cases a
  · exact s_charge _
  · exact b_charge _

theorem kets_eq (l : Levels) (i : Labels) :
    kets l i = source (state l i.1) (state l i.2) := by
  rw [kets,basis]
  apply transfer_even
  cases i.1
  · exact even_s _
  · exact even_b _

theorem kets_count (l : Levels) (i : Labels) :
    joint electrons.mat (kets l i) = total i • kets l i := by
  rw [kets_eq]
  exact source_charge (number_ket l _) (number_ket l _)

theorem Kmat_eq (l : Levels) (U d : ℝ) (i j : Labels) :
    Kmat l U d i j = -resol (sym l U d) (kets l i) (kets l j) := by
  rw [Kmat,of_apply,K,P_basis,← neg_one_smul ℝ (P l _),smul_br,← P_adj,P_basis,
    ← transfer_adj,neg_one_mul]
  rfl

theorem Kmat_sym (l : Levels) (U d : ℝ) (i j : Labels) :
    Kmat l U d i j = Kmat l U d j i := by rw [Kmat_eq,Kmat_eq,resol_swap]

theorem K_diag (l : Levels) (U d : ℝ) :
    Kmat l U d (false,false) (false,false) = -B22 l U d ∧
    Kmat l U d (false,true) (false,true) = -B24 l U d ∧
    Kmat l U d (true,false) (true,false) = -B24 l U d ∧
    Kmat l U d (true,true) (true,true) = -B44 l U d := by
  simp only [Kmat_eq,kets_eq,state,ite_true,Bool.false_eq_true,ite_false]
  refine ⟨rfl,rfl,?_,rfl⟩
  rw [source_swap (sUnit l),← neg_one_smul ℝ (source _ _)ᵀ,
    resol_smul,smul_resol,resol_flip,neg_one_mul,neg_one_mul,neg_neg]
  rfl

theorem K_hop (l : Levels) (U d : ℝ) :
    Kmat l U d (false,true) (true,false) = -J l U d/2 := by
  rw [Kmat_eq,kets_eq,kets_eq,J,(split_resol l U d).1,(split_resol l U d).2]
  change -resol (sym l U d) (srcSB l) (source (bUnit l) (sUnit l)) = _
  rw [source_swap (sUnit l),← neg_one_smul ℝ (source _ _)ᵀ,smul_resol]
  unfold srcSB
  ring

variable {l : Levels} {U d : ℝ}

theorem Matches.kets_high (h : Matches l U d) (i : Labels) :
    Above (sym l U d) (kets l i) (gap+gap) := by
  rw [kets_eq]
  obtain ⟨a,b⟩ := i
  cases a <;> cases b
  · exact h.aboveSS.weaken (by norm_num [gap])
  · exact h.aboveSB
  · exact h.aboveBS
  · exact h.aboveBB.weaken (by norm_num [gap])

theorem Matches.first_order (h : Matches l U d) (X : Two) :
    P l (transfer (P l X)) = 0 := by
  apply sum_eq_zero
  intro i _
  have he : br (basis l i) (transfer (P l X)) = 0 := by
    rw [← transfer_adj,← kets,← (h.kets_high i).solve (by norm_num [gap]),
      joint_adj (sym l U d),h.P_zero,zero_br]
  rw [he,zero_smul]

theorem Matches.K_off (h : Matches l U d) {i j : Labels} (hne : total i ≠ total j) :
    Kmat l U d i j = 0 := by
  rw [Kmat_eq,resol_charge (kets_count l i) (kets_count l j) hne
    (h.kets_high _) (h.kets_high _) (by norm_num [gap]),neg_zero]

end Local
end Plaquette
