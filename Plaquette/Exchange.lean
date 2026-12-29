module

public import Plaquette.KMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The easy-plane second-order exchange on two isolated squares at the crossing.
The conclusion is an exact identity of operators on two isolated squares.
It contains no claim about convergence of an expansion in the crystal. -/

@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Local
open Tensor

/-- The sign of z is positive on the four-electron state. -/
def sz (a : Bool) := (count a - 3)/2
def sp (a b : Bool) : ℝ := if a = true ∧ b = false then 1 else 0

/-- x⊗x+y⊗y, expressed in terms of raising and lowering. -/
def transverse (i j : Labels) : ℝ :=
  (sp i.1 j.1 * sp j.2 i.2 + sp j.1 i.1 * sp i.2 j.2)/2

def spinLink (c j z f : ℝ) : Sq Labels := Matrix.of fun i k =>
  (if i = k then c + z * sz i.1 * sz i.2 + f * (sz i.1 + sz i.2) else 0)
    - j * transverse i k

def constant (l : Levels) (U d : ℝ) := -B24 l U d + anis l U d/4
def bias (l : Levels) (U d : ℝ) := (B22 l U d - B44 l U d)/2

theorem pair_state (l : Levels) (a b : Bool) :
    state l a ⬝ᵥ (pairD *ᵥ state l b) = m0 l * sp a b := by
  obtain ⟨h1,h2,h3,h4⟩ := pair_values l
  cases a <;> cases b <;> simp [state,sp,h1,h2,h3,h4]

theorem z_state (l : Levels) (a : Bool) :
    (1/2:ℝ) • ((electrons.mat - (3:ℝ) • 1) *ᵥ state l a) = sz a • state l a := by
  rw [sub_mulVec,smul_mulVec,one_mulVec,number_ket,← sub_smul,smul_smul,sz]
  congr 1
  ring

/-- Scalar change of basis for any number-conserving matrix with these entries.
Keeping the coefficients abstract avoids reducing the resolvent during arithmetic. -/
theorem spin_form (A : Sq Labels) (x y z j : ℝ)
    (h1 : A (false,false) (false,false) = -x)
    (h2 : A (false,true) (false,true) = -y)
    (h3 : A (true,false) (true,false) = -y)
    (h4 : A (true,true) (true,true) = -z)
    (hp : A (false,true) (true,false) = -j/2)
    (hq : A (true,false) (false,true) = -j/2)
    (hoff : ∀ {i k}, total i ≠ total k → A i k = 0) :
    A = spinLink (-y + (2*y-x-z)/4) j (2*y-x-z) ((x-z)/2) := by
  ext ⟨a,b⟩ ⟨c,d'⟩
  cases a <;> cases b <;> cases c <;> cases d' <;>
    first
    | rw [h1]
    | rw [h2]
    | rw [h3]
    | rw [h4]
    | rw [hp]
    | rw [hq]
    | rw [hoff (by norm_num [total,count])]
  all_goals norm_num [spinLink,transverse,sp,sz,count]
  all_goals ring

theorem Matches.K_spin {l : Levels} {U d : ℝ} (h : Matches l U d) :
    Kmat l U d = spinLink (constant l U d) (J l U d) (anis l U d) (bias l U d) := by
  obtain ⟨h1,h2,h3,h4⟩ := K_diag l U d
  have hp := K_hop l U d
  have hq := (Kmat_sym l U d (true,false) (false,true)).trans hp
  exact spin_form _ _ _ _ _ h1 h2 h3 h4 hp hq h.K_off

/-- Uniform microscopic two-square theorem. Only the two couplings and
their closed-rectangle conditions are inputs. -/
theorem square_link (U d : ℝ) (hu : 3/2 ≤ U) (hU : U ≤ 3)
    (hd : -(1/10) ≤ d) (hD : d ≤ 13/20) :
    ∃ l : Levels,
      (∀ a b, state l a ⬝ᵥ state l b = if a = b then 1 else 0) ∧
      (∀ a, singletXY (state l a) ∧ electrons.mat *ᵥ state l a = count a • state l a) ∧
      (∀ a, base l U d *ᵥ state l a = 0) ∧
      (∀ x, (11/1000:ℝ) * (x ⬝ᵥ x - x ⬝ᵥ project l x) ≤ x ⬝ᵥ (base l U d *ᵥ x)) ∧
      8/25 < m0 l ∧
      (∀ a b, state l a ⬝ᵥ (pairD *ᵥ state l b) = m0 l * sp a b) ∧
      (∀ X, joint (base l U d) X = 0 ↔ P l X = X) ∧
      (∀ X, joint (base l U d) (G l U d X) = X - P l X ∧
        G l U d (joint (base l U d) X) = X - P l X ∧
        P l (G l U d X) = 0 ∧ G l U d (P l X) = 0) ∧
      (∀ X, P l (transfer (P l X)) = 0) ∧
      Kmat l U d = spinLink (constant l U d) (J l U d) (anis l U d) (bias l U d) ∧
      38 < J l U d ∧ 31 < anis l U d ∧ 11/100 < J l U d - anis l U d := by
  obtain ⟨l,h⟩ := exists_levels ((box_eq _ _).mpr ⟨hu,hU,hd,hD⟩)
  refine ⟨l,norm_state l,fun a => ⟨?_,number_ket l a⟩,?_,h.fock_gap,h.lower_overlap,
    pair_state l,h.pair_kernel,h.reduced,h.first_order,h.K_spin,h.exchange⟩
  · cases a
    · exact s_singlet l
    · exact b_singlet l
  · intro a
    cases a
    · exact h.s_zero
    · exact h.b_zero

end Local
end Plaquette
