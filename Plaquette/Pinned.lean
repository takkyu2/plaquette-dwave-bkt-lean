module

public import Plaquette.SeamCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! A pair of distinct channels in a single block is a square integrable boundary signal. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open NormedSpace Filter Topology


variable {C α J : Type} [Fintype C] [DecidableEq C] [DecidableEq α]

def spur (r : ℝ) (c : C) (i : C) : ℝ := if i = c then r else 0

theorem spur_dot (r : ℝ) (a b : C) :
    (spur r a) ⬝ᵥ (spur r b) = if a = b then r^2 else 0 := by
  rw [dotProduct]
  simp only [spur,ite_mul,zero_mul,Finset.sum_ite_eq',mem_univ,ite_true]
  split <;> simp_all [sq]

theorem spur_insert {κ : Type} (r : ℝ) (a : C) (F : C → Sq κ) :
    (∑ i, spur r a i • F i) = r • F a := by
  simp [spur,ite_smul]

def strike (r : ℝ) (t : α) (v : Bool → C) : Signal C α :=
  fun u => if u = t then spur r (v false) - spur r (v true) else 0

theorem strike_insert {κ : Type} (r : ℝ) (t u : α) (v : Bool → C) (F : C → Sq κ) :
    (∑ i, strike r t v u i • F i) =
      if u = t then r • F (v false) - r • F (v true) else 0 := by
  by_cases hu : u = t <;> simp [strike,hu,sub_smul,Finset.sum_sub_distrib,spur_insert]

omit [DecidableEq C] in
theorem metric_at {l : List α} {t : α} (hl : l.Nodup) (ht : t ∈ l)
    (a : C → ℝ) (b : Signal C α) :
    metric l (fun u => if u = t then a else 0) b = a ⬝ᵥ b t := by
  induction l with
  | nil => simp at ht
  | cons u l ih =>
    obtain ⟨hu,hh⟩ := List.nodup_cons.mp hl
    rcases List.mem_cons.mp ht with h|h
    · subst u
      have hv : (l.map (fun u => (if u = t then a else 0) ⬝ᵥ b u)).sum = 0 := by
        have he : l.map (fun u => (if u = t then a else 0) ⬝ᵥ b u) =
            l.map (fun _ => (0:ℝ)) := by
          apply List.map_congr_left
          intro i hi
          rw [ite_eq_right (show i ≠ t by rintro rfl; contradiction),zero_dotProduct]
        rw [he]; simp
      simp only [metric,List.map_cons,List.sum_cons,ite_true,hv,add_zero]
    · have hv : u ≠ t := by rintro rfl; contradiction
      have hi := ih hh h
      unfold metric at *
      simpa only [List.map_cons,List.sum_cons,hv,ite_false,zero_dotProduct,zero_add] using hi

variable [DecidableEq J]

theorem grouped_signals (r : ℝ) {l : List α} (hl : l.Nodup)
    (t : J → α) (v : J → Bool → Bool → C) (h : ∀ i, t i ∈ l)
    (hv : ∀ i j b c x y, t i = t j → v i b x = v j c y → i = j ∧ b = c ∧ x = y) :
    Signals l (fun i b => strike r (t i) (v i b)) (2*r^2) := by
  refine ⟨by positivity,?_⟩
  intro i j b c
  unfold strike
  rw [metric_at hl (h i)]
  split
  next ht =>
    rw [sub_dotProduct,dotProduct_sub,dotProduct_sub]
    simp only [spur_dot]
    by_cases hij : i = j ∧ b = c
    · obtain ⟨rfl,rfl⟩ := hij
      have hn : v i b false ≠ v i b true := fun he =>
        Bool.false_ne_true (hv _ _ _ _ _ _ rfl he).2.2
      simp [hn,Ne.symm hn]; ring
    · have hn (x y) : v i b x ≠ v j c y := fun he =>
        hij ⟨(hv _ _ _ _ _ _ ht he).1,(hv _ _ _ _ _ _ ht he).2.1⟩
      simp [hn,hij]
  next ht =>
    have hij : i ≠ j := fun he => ht (congrArg t he)
    simp [hij]


end Surface
end Plaquette
