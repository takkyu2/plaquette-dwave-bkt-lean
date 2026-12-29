module

public import Plaquette.PackedImage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Exact extraction of all the required entries of a sparse row product. -/
@[expose] public section
open Finset
namespace Plaquette
namespace Forge

open Sparse (Row weight)
variable {m : ℕ}

def act (x : Fin m → ℤ) : Row m → ℤ
  | [] => 0
  | (k,z)::s => z * x k + act x s

theorem act_abs {x : Fin m → ℤ} {d : ℕ} (h : ∀ i, (x i).natAbs ≤ d) (r : Row m) :
    (act x r).natAbs ≤ weight r * d := by
  induction r with
  | nil => simp [act]
  | cons a r ih =>
    obtain ⟨j,z⟩ := a
    rw [act,weight,add_mul]
    refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ ih)
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (h j)

theorem act_step (x y z : Fin m → ℤ) (h : ∀ i, x i = y i + base * z i) (r : Row m) :
    act x r = act y r + base * act z r := by
  induction r with
  | nil => simp [act]
  | cons a r ih =>
    rcases a with ⟨j,w⟩
    rw [act,act,act,ih,h]
    ring

theorem act_real (x : Fin m → ℤ) (r : Row m) :
    (act x r : ℝ) = Sparse.run r (fun k => (x k : ℝ)) := by
  induction r with
  | nil => simp [act]
  | cons a r ih =>
    rcases a with ⟨j,w⟩
    rw [act,Sparse.run_cons,Int.cast_add,Int.cast_mul,ih]

variable (v w : Fin m → ℕ) (r : Row m)
def entry (j : ℕ) : ℤ := act (fun k => part (v k) (w k) j) r
def packed : ℤ := act (fun k => raw (v k) (w k)) r
def suffix (j : ℕ) : ℤ := act (fun k => tower (v k) offs (w k+1) j) r

theorem suffix_zero : suffix v w r 0 = packed v w r := by
  simp only [suffix,packed,tower,raw,pow_zero,Nat.div_one,Nat.sub_zero]

theorem suffix_next (j : ℕ) :
    suffix v w r j = entry v w r j + base * suffix v w r (j+1) :=
  act_step _ _ _ (fun _ => peel _ _ _ _) r

theorem unpack {h : ℕ} (a : ∀ k, header (v k) (w k) = true)
    (b : weight r ≤ 80000) (t : test (packed v w r) h = true) {i : ℕ} (l : i ≤ h) :
    (i < h → (entry v w r i).natAbs ≤ err) ∧
    (i = h → 274877906944000 ≤ entry v w r i) := by
  let y := packed v w r
  have forward (j : ℕ) (lj : j ≤ h) (e : suffix v w r j = rest y h j) :
      entry v w r j = out y h j ∧ suffix v w r (j+1) = rest y h (j+1) := by
    rw [suffix_next,step y h j lj] at e
    have c : (entry v w r j).natAbs ≤ 80000 * offs :=
      (act_abs (fun k => (small (a k) j).1) r).trans (Nat.mul_le_mul_right _ b)
    have d : (out y h j).natAbs ≤ base / 2 := (result t lj).1
    norm_num only [base,offs,Nat.cast_ofNat] at c d e
    rcases lt_trichotomy (suffix v w r (j+1)) (rest y h (j+1)) with s|s|s <;> omega
  have g : suffix v w r i = rest y h i := by
    induction i with
    | zero => rw [suffix_zero,origin]
    | succ j ih => exact (forward j (by omega) (ih (by omega))).2
  rw [(forward i l g).1]
  exact (result t l).2

end Forge
end Plaquette
