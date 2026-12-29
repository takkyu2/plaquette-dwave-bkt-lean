module

public import Plaquette.MolDuoCuts
public import Plaquette.MolReset
public import Plaquette.EnergyLaw
public import Plaquette.Virial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! A simple graph of seven-site molecules with arbitrary real bond amplitudes of magnitude at most two. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

structure Fabric (κ I E : Type) [Fintype κ] [DecidableEq κ] [Fintype E] [DecidableEq I] where
  lvl : Levels
  site : I → Rep κ
  outside : ∀ ⦃i j⦄, i ≠ j → Apart (site i) (site j)
  left : E → I
  right : E → I
  sign : E → ℝ
  amplitude : ∀ e, |sign e| ≤ 2
  diff : ∀ e, left e ≠ right e
  simple : ∀ ⦃e f⦄, ({left e,right e} : Finset I) = {left f,right f} → e = f
  degree : ∀ i, (univ.filter (fun e => i = left e ∨ i = right e)).card ≤ 70

theorem self_match (l : Levels) : Matches l l.U l.d := ⟨rfl,rfl⟩

namespace Fabric
variable {κ I E : Type} [Fintype κ] [DecidableEq κ] [DecidableEq I]
    [Fintype E] (G : Fabric κ I E)

abbrev l (e : E) := G.site (G.left e)
abbrev r (e : E) := G.site (G.right e)
abbrev gate (i : I) := Duo.oneP (G.site i) G.lvl
def exc (i : I) := 1 - G.gate i
abbrev localH (i : I) := Duo.oneH (G.site i) G.lvl G.lvl.U G.lvl.d

def ends (e : E) : Finset I := {G.left e,G.right e}
def starAt (i : I) : Finset E := univ.filter (fun e => i ∈ G.ends e)
def touch (s : Finset I) : Finset E := univ.filter (fun e => G.left e ∈ s ∨ G.right e ∈ s)

def P (e : E) := Duo.bed2 (G.l e) (G.r e) G.lvl
def T (e : E) := G.sign e • beam (G.l e) (G.r e)
def X (e : E) := G.sign e • Duo.move2 (G.l e) (G.r e) G.lvl G.lvl.U G.lvl.d
def W (e : E) := -(G.sign e * G.sign e) •
  Duo.link (G.l e) (G.r e) G.lvl G.lvl.U G.lvl.d
def A (e : E) := Duo.sum2 (G.l e) (G.r e) G.lvl G.lvl.U G.lvl.d

def S (e : E) := G.X e - (G.X e)ᵀ
def O (e : E) := G.T e * G.P e + G.P e * G.T e
def R (e : E) := G.T e - G.O e
def Y (e : E) := G.T e - (1/2:ℝ) • G.O e
def rotation := ∑ e, G.S e
def V (e : E) := lie G.rotation (G.Y e)

theorem apart (e : E) : Apart (G.l e) (G.r e) := G.outside (G.diff e)
@[simp] theorem at_end (e : E) (i : I) : i ∈ G.ends e ↔ i = G.left e ∨ i = G.right e := by
  simp [ends]

@[simp] theorem in_star (e : E) (i : I) : e ∈ G.starAt i ↔ i ∈ G.ends e := by
  simp [starAt]

@[simp] theorem in_touch (e : E) (s : Finset I) :
    e ∈ G.touch s ↔ G.left e ∈ s ∨ G.right e ∈ s := by simp [touch]

@[simp] theorem ends_card (e : E) : (G.ends e).card = 2 := by simp [ends,G.diff]

theorem lone {e f : E} (h : e ≠ f) : ∃ i ∈ G.ends e, i ∉ G.ends f := by
  by_contra! hs
  exact h (G.simple (Finset.eq_of_subset_of_card_le (fun i hi => hs i hi)
    (by change (G.ends f).card ≤ (G.ends e).card; rw [G.ends_card,G.ends_card])))

theorem star_cap (i : I) : (G.starAt i).card ≤ 70 := by
  simpa only [starAt,at_end] using G.degree i

theorem touch_cap [DecidableEq E] (s : Finset I) : (G.touch s).card ≤ s.card * 70 := by
  have he : G.touch s = s.biUnion G.starAt := by
    ext e
    simp only [in_touch,mem_biUnion,in_star,at_end]
    constructor
    · rintro (h|h)
      · exact ⟨_,h,Or.inl rfl⟩
      · exact ⟨_,h,Or.inr rfl⟩
    · rintro ⟨i,hi,rfl|rfl⟩
      · exact Or.inl hi
      · exact Or.inr hi
  rw [he]
  refine Finset.card_biUnion_le.trans ?_
  simpa using (sum_le_sum fun i (_ : i ∈ s) => G.star_cap i)

variable (e : E)


theorem gate_proj (i : I) : Projection (G.gate i) := (G.site i).proj (low_proj _)
theorem exc_proj (i : I) : Projection (G.exc i) := (G.gate_proj i).compl
theorem P_proj : Projection (G.P e) := Duo.bed_ok (G.apart e) _
theorem T_sym : (G.T e).IsSymm := (beam_sym (G.apart e)).smul _
theorem W_sym : (G.W e).IsSymm := (Duo.link_sym (G.apart e) _ _ _).smul _
theorem A_sym : (G.A e).IsSymm := Duo.sum_ok _ _ _ _ _
theorem P_left : G.gate (G.left e) * G.P e = G.P e := Duo.first ..
theorem P_right : G.gate (G.right e) * G.P e = G.P e := by
  rw [P,← Duo.opposite (G.apart e),Duo.first]
theorem X_left : G.gate (G.left e) * G.X e = 0 := by
  rw [X,Matrix.mul_smul,Duo.move_left (G.apart e) (self_match _),smul_zero]
theorem X_right : G.gate (G.right e) * G.X e = 0 := by
  rw [X,Matrix.mul_smul,Duo.move_right (G.apart e) (self_match _),smul_zero]

theorem clear_left : G.gate (G.left e) * G.T e * G.gate (G.left e) = 0 := by
  rw [T,Matrix.mul_smul,Matrix.smul_mul,Duo.clear (G.apart e),smul_zero]
theorem clear_right : G.gate (G.right e) * G.T e * G.gate (G.right e) = 0 := by
  rw [T,← beam_rev (G.apart e),Matrix.mul_smul,Matrix.smul_mul,Duo.clear (G.apart e).symm,smul_zero]

end Fabric
end Mol
end Plaquette
