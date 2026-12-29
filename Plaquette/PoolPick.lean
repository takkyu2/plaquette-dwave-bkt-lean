module

public import Plaquette.PoolRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! From one occupied or vacant slot to a full integer array on each of the two tori. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seed
open scoped Classical
open Matrix Finset Test Polymer Coarse
open Height hiding flat
variable {n j k : ℕ} {X Y : Label n} {o x y : Site n} {s h b p q r : ℝ}
    {I J : Flow n} {ψ φ : Face n} {m : Site n → ℤ}

open Coarse.Choices
variable {α β : Type} {a z : ℝ} {U : Finset ℤ} {T : ℝ → ℝ}
  {S : Set ℝ} {i : ℕ} {l : Bool} {π₀ : Picture n}

namespace Pool
variable {F F' : Pool n α} {G G' : Pool n β}

open Harmonic

theorem sum_modes (m : Site n → ℤ) : (∑ x, note x (m x)) = (0,m) := by
  ext
  all_goals simp [Prod.fst_sum,Prod.snd_sum,note,Pi.single_apply]

theorem sum_bonds (v : Current n) : (∑ x, digit x (v x)) = (realJ v,0) := by
  apply Prod.ext
  · funext i y
    simp only [Prod.fst_sum,digit,Finset.sum_apply]
    rw [sum_eq_single (y,i)]
    · simp [realJ,pin,dot]
    · rintro ⟨x,k⟩ _ h
      by_cases hi : k = i
      · have he : y ≠ x := by rintro rfl;exact h (by rw [hi])
        simp [pin,hi,dot,he]
      simp [pin,hi]
    simp
  simp [Prod.snd_sum,digit]

open AddMonoidAlgebra in
theorem select_modes (n j : ℕ) (z : ℝ) :
    (modes n j).select z = ∑ m ∈ grid (Site n) j, single (0,m) 1 := by
  refine (grid_gas (U := (Theta.band j).erase 0) (i:=j)
    (fun x : Site n × ℤ => (single (note x.1 x.2) 1 : Ring n))
    (fun x t => single (note x t) 1) ?_).trans ?_
  · intro x
    rw [← add_sum_erase _ _ (show 0 ∈ Theta.band j by simp)]
    congr 1
    simp [one_def,note];rfl
  simp [prod_single,sum_modes]

def width (a : ℝ) (i : ℕ) (z : ℝ) (v : Current n) : ℝ :=
  ∏ x, Theta.lift (Theta.coeff a i z) (v x)

open AddMonoidAlgebra in
theorem select_bonds (n i : ℕ) (a z : ℝ) :
    (bonds n a i).select z =
      ∑ v ∈ grid (Bond n) (Theta.size i), single (realJ v,0) (width a i z v : ℂ) := by
  refine (grid_gas (U := Theta.band (Theta.size i)) (i:=Theta.size i)
    (fun x : Bond n × ℤ => (single (digit x.1 x.2) (Theta.coeff a i z x.2 : ℂ) : Ring n))
    (fun x t => single (digit x t) (Theta.lift (Theta.coeff a i z) t : ℂ)) ?_).trans ?_
  · intro x
    simp only [Theta.lift,Complex.ofReal_add,AddMonoidAlgebra.single_add,sum_add_distrib]
    congr 1
    rw [sum_eq_single_of_mem 0 (by simp)]
    · simp [Theta.point,one_def,digit];rfl
    intro k _ hk
    simp [Theta.point,hk]
  simp [prod_single,sum_bonds,width]

end Pool

end Seed
end Plaquette
