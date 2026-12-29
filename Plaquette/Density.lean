module

public import Plaquette.Orbit
import Mathlib.Tactic.Ring

/-! Density matrices computed from the same eight electronic operators.
The four orbital classes below are verified, not assumed by symmetry. -/

@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Local
open Sparse Tensor

abbrev Triple := Fin 3 → Rw

def probe : Option Rule → Op Orb
  | none => 1
  | some r => r.mat

def stepRow : Option Rule → Rw → Rw
  | none, v => v
  | some r, v => subst v r.row

theorem stepRow_eq (k : Option Rule) (v : Rw) (x : Vec) :
    ket (stepRow k v) ⬝ᵥ x = ket v ⬝ᵥ (probe k *ᵥ x) := by
  cases k
  · rw [stepRow,probe,one_mulVec]
  · rw [stepRow,probe,ket_step]

def stripe {α : Type} [Zero α] (p q r : α) (i j : Orb) : α :=
  if i = j then p else if i.val / 4 ≠ j.val / 4 then 0 else
    if i.val % 2 ≠ j.val % 2 then q else r

def densities (k : Option Rule) (t u : Bool) (v w : Triple)
    (m : Orb → Orb → ZForm 3) : Bool :=
  allFin fun i => allFin fun j =>
    metric (fun h => stepRow k (send t i (v h))) (fun h => send u j (w h)) (m i j)

def triEval (m : ZForm 3) (a b c d : ℝ) :=
  a * (c * m 0 0 + m 0 1 + d * m 0 2) +
     (c * m 1 0 + m 1 1 + d * m 1 2) +
  b * (c * m 2 0 + m 2 1 + d * m 2 2)

variable {k : Option Rule} {t u : Bool} {v w : Triple} {m : Orb → Orb → ZForm 3}

theorem densities_eq (h : densities k t u v w m = true) (a b c d : ℝ) (i j : Orb) :
    (act1 t i *ᵥ combine v a b) ⬝ᵥ (probe k *ᵥ (act1 u j *ᵥ combine w c d)) =
      triEval (m i j) a b c d := by
  rw [densities] at h
  have hh := (allFin_eq _).mp ((allFin_eq _).mp h i) j
  have he (p q : Fin 3) :
      (act1 t i *ᵥ ket (v p)) ⬝ᵥ (probe k *ᵥ (act1 u j *ᵥ ket (w q))) =
       (m i j p q:ℝ) := by
    simpa only [stepRow_eq,send_eq] using gram hh p q
  simp only [combine,mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,he,triEval]
  ring

theorem triEval_stripe (p q r : ZForm 3) (a b c d : ℝ) (i j : Orb) :
    triEval (stripe p q r i j) a b c d =
    stripe (triEval p a b c d) (triEval q a b c d) (triEval r a b c d) i j := by
  have h : triEval 0 a b c d = 0 := by simp [triEval]
  unfold stripe
  split_ifs <;> first | rfl | exact h

theorem stripe_product (p q r u v w : ℝ) :
    ∑ i, ∑ j, stripe p q r i j * stripe u v w i j = 8*p*u + 16*q*v + 8*r*w := by
  norm_num [Orb,stripe,Fin.sum_univ_succ]
  ring

end Local
end Plaquette
