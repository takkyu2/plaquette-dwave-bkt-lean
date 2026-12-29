module

public import Plaquette.PackedRow
public import Plaquette.BlockCongruence
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! A table need not be trusted to preserve the word ordering or any symmetry.
The inverse lookup and the action on every original row are checked. -/
@[expose] public section
open Finset
namespace Plaquette
namespace Forge

open Matrix Tensor
open Sparse (Row weight)
variable {m : ℕ}

structure Table (m : ℕ) where
  sector : Fin m → ℕ
  index : Fin m → ℕ
  neg : Fin m → Bool
  value : Fin m → ℕ
  decode : ℕ → ℕ → ℕ

namespace Table
variable (P : Table m)

def sgn (i : Fin m) : ℤ := if P.neg i then -1 else 1
def shift (i : Fin m) (r : Row m) : Row m :=
  r.map fun p => (p.1, P.sgn i * P.sgn p.1 * p.2)

def audit (i : Fin m) (r : Row m) : Bool :=
  let s := P.shift i r
  (P.decode (P.sector i) (P.index i) == i.val) &&
  header (P.value i) (P.index i) &&
  r.all (fun p => P.sector p.1 == P.sector i) &&
  decide (weight s ≤ 80000) &&
  test (packed P.value P.index s) (P.index i)

structure Valid (rows : Fin m → Row m) (i : Fin m) : Prop where
  back : P.decode (P.sector i) (P.index i) = i.val
  head : header (P.value i) (P.index i) = true
  same : ∀ p ∈ rows i, P.sector p.1 = P.sector i
  bound : weight (P.shift i (rows i)) ≤ 80000
  ok : test (packed P.value P.index (P.shift i (rows i))) (P.index i) = true

theorem valid_of_audit (rows : Fin m → Row m) (i : Fin m)
    (a : P.audit i (rows i) = true) : P.Valid rows i := by
  simp only [audit,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at a
  exact ⟨a.1.1.1.1,a.1.1.1.2,a.1.1.2,a.1.2,a.2⟩

noncomputable section
theorem sq_sgn (i : Fin m) : (P.sgn i : ℝ) * P.sgn i = 1 := by
  unfold sgn
  split <;> norm_num

theorem abs_sgn (i : Fin m) : |(P.sgn i : ℝ)| = 1 := by
  unfold sgn
  split <;> norm_num

def witness : Sq (Fin m) := Matrix.of fun i j =>
  if P.sector i = P.sector j then
    (P.sgn j : ℝ) * P.sgn i * (part (P.value i) (P.index i) (P.index j) : ℝ)
  else 0

theorem extract (i j : Fin m) (r : Row m) (s : ∀ p ∈ r, P.sector p.1 = P.sector i) :
    Sparse.run r (fun k => P.witness k j) =
      if P.sector i = P.sector j then
        (P.sgn j : ℝ) * P.sgn i * (entry P.value P.index (P.shift i r) (P.index j) : ℝ)
      else 0 := by
  unfold entry
  rw [act_real]
  induction r with
  | nil => simp [shift]
  | cons p r ih =>
    rcases p with ⟨k,z⟩
    rw [Sparse.run_cons,ih (fun q hq => s q (List.mem_cons_of_mem _ hq))]
    have e : P.sector k = P.sector i := s (k,z) (List.mem_cons_self)
    rw [show P.shift i ((k,z)::r) = (k,P.sgn i * P.sgn k * z)::P.shift i r from rfl,
      Sparse.run_cons,witness,Matrix.of_apply]
    simp only [e,Int.cast_mul]
    split
    · linear_combination - (z : ℝ) * (P.sgn j : ℝ) * (P.sgn k : ℝ) *
        (part (P.value k) (P.index k) (P.index j) : ℝ) * P.sq_sgn i
    · ring

theorem verified (A : Sq (Fin m)) (rows : Fin m → Row m)
    (a : ∀ i, P.audit i (rows i) = true)
    (e : ∀ x : Fin m → ℝ, ∀ i, (A *ᵥ x) i = Sparse.run (rows i) x) :
    Triangular A P.witness P.index := by
  have h := fun i => P.valid_of_audit rows i (a i)
  have diff (i j : Fin m) (u : P.index i ≤ P.index j) (ne : i ≠ j)
      (s : P.sector i = P.sector j) : P.index i < P.index j := by
    apply u.lt_of_ne
    intro g
    exact ne (Fin.ext (by rw [← (h i).back,← (h j).back,s,g]))
  have prod (i j : Fin m) :
      (A * P.witness) i j = if P.sector i = P.sector j then
        (P.sgn j : ℝ) * P.sgn i * (entry P.value P.index (P.shift i (rows i)) (P.index j) : ℝ)
      else 0 :=
    (e (fun k => P.witness k j) i).trans (P.extract i j _ (h i).same)
  have get (i j : Fin m) (l : P.index j ≤ P.index i) :=
    unpack P.value P.index _ (fun k => (h k).head) (h i).bound (h i).ok l
  constructor
  · intro i j
    simp only [witness,Matrix.of_apply]
    split
    · rw [abs_mul,abs_mul,abs_sgn,abs_sgn,one_mul,one_mul,← Int.cast_abs,← Int.natCast_natAbs]
      have p := (small (h i).head (P.index j)).1
      unfold offs at p
      exact_mod_cast p
    · norm_num
  · intro i j u ne
    simp only [witness,Matrix.of_apply]
    split
    · rename_i s
      rw [(small (h i).head _).2 (diff i j u ne s)]
      simp
    · rfl
  · intro i
    simp only [witness,Matrix.of_apply,ite_true,sq_sgn,one_mul,diag (h i).head]
    norm_num [scale]
  · intro i
    rw [prod,ite_eq_left rfl,sq_sgn,one_mul]
    exact_mod_cast (get i i le_rfl).2 rfl
  · intro i j u ne
    rw [prod]
    split
    · rename_i s
      rw [abs_mul,abs_mul,abs_sgn,abs_sgn,one_mul,one_mul,← Int.cast_abs,← Int.natCast_natAbs]
      have p := (get i j u).1 (diff j i u ne.symm s.symm)
      unfold err at p
      exact_mod_cast p
    · norm_num

end
end Table

end Forge
end Plaquette
