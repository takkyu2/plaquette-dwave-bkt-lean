module

public import Plaquette.CycleBox
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Abel

/-! Coordinates of a general cut through the Cartesian lattice. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
open Mirror

abbrev Grid (n d : ℕ) := Fin n → Cycle d
abbrev Trans {n : ℕ} (a : Fin n) := {i : Fin n // i ≠ a}
abbrev Slice {n : ℕ} (a : Fin n) (d : ℕ) := Trans a → Cycle d

variable {n d : ℕ} (a : Fin n)

def step {I : Type} [DecidableEq I] (i : I) (x : I → Cycle d) (j : I) :=
  if j = i then x j + 1 else x j

theorem step_ne {I : Type} [DecidableEq I] (i : I) (x : I → Cycle d) : step i x ≠ x := by
  intro h
  have he := congrFun h i
  rw [step,ite_eq_left rfl] at he
  exact next_ne _ he

def flat (a : Fin n) (d : ℕ) : Grid n d ≃ Cycle d × Slice a d :=
  Equiv.piSplitAt a (fun _ => Cycle d)

def cell (z : Cycle d) (t : Slice a d) : Grid n d := (flat a d).symm (z,t)

theorem cell_ax (z : Cycle d) (t : Slice a d) : cell a z t a = z :=
  congrArg Prod.fst ((flat a d).apply_symm_apply (z,t))

theorem cell_tr (z : Cycle d) (t : Slice a d) (i : Trans a) : cell a z t i.val = t i := by
  exact congrFun (congrArg Prod.snd ((flat a d).apply_symm_apply (z,t))) i

theorem cell_idx (z : Cycle d) (t : Slice a d) {i : Fin n} (hi : i ≠ a) :
    cell a z t i = t ⟨i,hi⟩ := cell_tr _ _ _ ⟨_,_⟩

theorem along (z : Cycle d) (t : Slice a d) :
    step a (cell a z t) = cell a (z+1) t := by
  funext i
  by_cases h : i = a
  · subst i; simp [step,cell_ax]
  · rw [step,ite_eq_right h,cell_idx _ _ _ h,cell_idx _ _ _ h]

theorem across (z : Cycle d) (t : Slice a d) (i : Trans a) :
    step i.val (cell a z t) = cell a z (step i t) := by
  funext j
  by_cases h : j = a
  · subst j; rw [step,ite_eq_right i.property.symm,cell_ax,cell_ax]
  · simp only [step,cell_idx _ _ _ h]
    exact if_congr ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩ rfl rfl

variable {A : Type}

def layout (A : Type) (b : Cycle d) : Row d (Slice a d × A) ⊕ Row d (Slice a d × A) ≃
    Grid n d × A :=
  (Equiv.sumProdDistrib _ _ _).symm.trans
    (((cycleEq b).prodCongr (Equiv.refl _)).trans
      ((Equiv.prodAssoc _ _ _).symm.trans ((flat a d).symm.prodCongr (Equiv.refl _))))

theorem layout_l (b : Cycle d) (j : Fin (d+1)) (t : Slice a d) (i : A) :
    layout a A b (.inl (j,t,i)) = (cell a (ahead b j) t,i) := rfl

theorem layout_r (b : Cycle d) (j : Fin (d+1)) (t : Slice a d) (i : A) :
    layout a A b (.inr (j,t,i)) = (cell a (back b j) t,i) := rfl

variable {M : Type} [AddCommMonoid M]

theorem split_grid (b : Cycle d) (f : Grid n d → M) :
    ∑ x, f x =
      (∑ j, ∑ t, f (cell a (ahead b j) t)) + ∑ j, ∑ t, f (cell a (back b j) t) := by
  rw [← Equiv.sum_comp (flat a d).symm,Fintype.sum_prod_type,← Equiv.sum_comp (cycleEq b),
    Fintype.sum_sum_type]
  rfl

theorem split_axis (f : Fin n → M) : ∑ i, f i = f a + ∑ i : Trans a, f i.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype (· = a)]
  congr 1
  let : Fintype {i : Fin n // i = a} := Subtype.fintype (· = a)
  let t : {i : Fin n // i = a} := ⟨a,rfl⟩
  exact (Finset.sum_eq_single_of_mem t (mem_univ _) (by
    intro j _ hj
    exact False.elim (hj (Subtype.ext j.property))))

theorem sum_layers [Fintype A] (b : Cycle d) (f : Grid n d → A → M) :
    ∑ x, ∑ i, f x i =
      (∑ j, ∑ u : Slice a d × A, f (cell a (ahead b j) u.1) u.2) +
        ∑ j, ∑ u : Slice a d × A, f (cell a (back b j) u.1) u.2 := by
  rw [split_grid a b]
  simp only [Fintype.sum_prod_type]

end Crystal
end Plaquette
