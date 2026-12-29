module

public import Plaquette.CellPack
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Combining layers of commuting products and tracing one factor at a time. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {R : Type} [Monoid R] {D : Finset α} {f g : α → R}

theorem Separate.both (hf : Separate D f) (hg : Separate D g)
    (hc : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → Commute (f i) (g j)) :
    Separate D (fun i => f i * g i) := by
  intro i hi j hj he
  exact ((hf hi hj he).mul_right (hc i hi j hj he)).mul_left
    (((hc j hj i hi (Ne.symm he)).symm).mul_right (hg hi hj he))

theorem Separate.mul (hf : Separate D f) (hg : Separate D g)
    (hc : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → Commute (f i) (g j)) :
    pack D f * pack D g = pack D (fun i => f i*g i) := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert i D hi ih =>
    have hs := subset_insert i D
    have hm := ih (hf.mono hs) (hg.mono hs) (fun j hj k hk => hc j (hs hj) k (hs hk))
    have hh : Commute (g i) (pack D f) := pack_commute fun j hj =>
      (hc j (hs hj) i (mem_insert_self ..) (by rintro rfl;contradiction)).symm
    rw [hf.insert_head hi,hg.insert_head hi,(hf.both hg hc).insert_head hi,← hm,
      mul_assoc,← mul_assoc (pack D f),← hh.eq,mul_assoc,mul_assoc]

theorem pack_sum_induction {P : R → Prop} (h1 : P 1)
    (hm : ∀ X Y, P X → P Y → P (X*Y)) (hs : ∀ i ∈ D, P (f i)) : P (pack D f) := by
  suffices ∀ l : List α, (∀ i ∈ l, P (f i)) → P (l.map f).prod from
    this D.toList (by simpa using hs)
  intro l
  induction l with
  | nil => simp [h1]
  | cons i l ih =>
    intro h
    simp only [List.map_cons,List.prod_cons]
    exact hm _ _ (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))


theorem pack_reverse {f : α → Sq κ} (h : Separate D f) :
    (pack D f)ᵀ = pack D (fun i => (f i)ᵀ) := by
  classical
  have hh : Separate D (fun i => (f i)ᵀ) := fun _ hi _ hj hn =>
    commute_tr (h hi hj hn)
  induction D using Finset.induction_on with
  | empty => simp
  | @insert i D hi ih =>
    have hs := subset_insert i D
    rw [h.insert_head hi,transpose_mul,hh.insert_last hi,ih (h.mono hs) (hh.mono hs)]

theorem pack_norm {f : α → Sq κ} [Nonempty κ] (h : Separate D f) :
    ‖pack D f‖ ≤ ∏ i ∈ D, ‖f i‖ := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert i D hi ih =>
    rw [h.insert_head hi,prod_insert hi]
    exact product_le le_rfl (ih (h.mono (subset_insert ..)))

theorem pack_scale {f : α → Sq κ} (c : α → ℝ) (h : Separate D f) :
    pack D (fun i => c i • f i) = (∏ i ∈ D, c i) • pack D f := by
  classical
  have hh : Separate D (fun i => c i • f i) :=
    fun _ hi _ hj hn => ((h hi hj hn).smul_left _).smul_right _
  induction D using Finset.induction_on with
  | empty => simp
  | @insert i D hi ih =>
    have hs := subset_insert i D
    rw [h.insert_head hi,hh.insert_head hi,prod_insert hi,ih (h.mono hs) (hh.mono hs),
      Matrix.smul_mul,Matrix.mul_smul,smul_smul]

end Cellar
end Plaquette
