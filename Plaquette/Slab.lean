module

public import Plaquette.Farther
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! An open slab with arbitrary even interactions within the layers and
single-electron transport between consecutive layers. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Mirror

abbrev Row (d : ℕ) (W : Type) := Fin (d+1) × W

variable {W : Type} {d : ℕ} [Fintype W] [DecidableEq W]
  {o : Row d W → ℕ} {X Y A : Op (Row d W)} {k : ℕ}

def short (o : Row d W → ℕ) (k : ℕ) (X : Op (Row d W)) :=
  ∀ i, k ≤ i.1.val → quiet X o i

def localRow (j : Fin (d+1)) (i : Row d W) := i.1 = j
def bridge (j : Fin d) (i : Row d W) := i.1 = j.castSucc ∨ i.1 = j.succ

theorem short.zero : short o k 0 := fun _ _ => ⟨anti.zero,anti.zero⟩

theorem short.add (h : short o k X) (g : short o k Y) : short o k (X+Y) :=
  fun i hi => ⟨(h i hi).1.add (g i hi).1,(h i hi).2.add (g i hi).2⟩

theorem short.smul (h : short o k X) (a : ℝ) : short o k (a • X) :=
  fun i hi => ⟨(h i hi).1.scale a,(h i hi).2.scale a⟩

theorem short.sum {α : Type} {f : α → Op (Row d W)} {s : Finset α}
    (h : ∀ i ∈ s, short o k (f i)) : short o k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact short.zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem short.weaken (h : short o k X) : short o (k+1) X :=
  fun i hi => h i (by omega)

theorem short.up (ho : Function.Injective o) {j : Fin (d+1)} (hj : j.val < k) (w : W) :
    short o k (create o (j,w)) := by
  intro i hi
  apply isolated ho
  intro he
  subst i
  exact Nat.not_le_of_lt hj hi

theorem short.near (ho : Function.Injective o) (h : short o k X)
    {p : Row d W → Prop} (ha : Inside o p A) (hp : ∀ i, p i → i.1.val < k) :
    short o k (bracket A X) := by
  intro i hi
  obtain ⟨hu,hv⟩ := ha.outside ho (i := i) (fun ht => (Nat.not_le_of_lt (hp i ht)) hi)
  exact ⟨(h i hi).1.bracket hu,(h i hi).2.bracket hv⟩

theorem short.away (h : short o k X) {p : Row d W → Prop}
    (ha : Inside o p A) (hp : ∀ i, p i → k ≤ i.1.val) :
    bracket A X = 0 := sub_eq_zero.mpr (ha X fun i hi => h i (hp i hi)).eq

theorem short.row (ho : Function.Injective o) (h : short o k X) {j : Fin (d+1)}
    (ha : Inside o (localRow j) A) : short o k (bracket A X) := by
  rcases lt_or_ge j.val k with hj|hj
  · exact h.near ho ha fun i hi => by rw [show i.1 = j from hi]; exact hj
  · rw [h.away ha fun i hi => by rw [show i.1 = j from hi]; exact hj]
    exact short.zero

theorem short.step (ho : Function.Injective o) (h : short o k X) {j : Fin d}
    (ha : Inside o (bridge j) A) : short o (k+1) (bracket A X) := by
  rcases lt_or_ge j.val k with hj|hj
  · apply h.weaken.near ho ha
    intro i hi
    rcases hi with hi|hi <;> rw [hi] <;> simp only [Fin.val_castSucc,Fin.val_succ] <;> omega
  · have hp : ∀ i : Row d W, bridge j i → k ≤ i.1.val := by
      intro i hi
      rcases hi with hi|hi <;> rw [hi] <;> simp only [Fin.val_castSucc,Fin.val_succ] <;> omega
    rw [h.away ha hp]
    exact short.zero

omit [DecidableEq W] in
theorem br_sum {α : Type} (s : Finset α) (f : α → Op (Row d W)) (X : Op (Row d W)) :
    bracket (∑ j ∈ s, f j) X = ∑ j ∈ s, bracket (f j) X := by
  simp only [bracket,Finset.sum_mul,Finset.mul_sum,sum_sub_distrib]

omit [DecidableEq W] in
theorem br_add (A B X : Op (Row d W)) :
    bracket (A+B) X = bracket A X + bracket B X := by
  rw [bracket,bracket,bracket,add_mul,mul_add]; abel

end Mirror
end Plaquette
