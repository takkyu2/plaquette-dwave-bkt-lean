module

public import Plaquette.MonAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Bounds against all continuation tests are stable under addition, scalar multiplication and multiplication on compatible supports. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Test
open Height

variable {n : ℕ} {X Y : Label n} {a j k : ℕ} {s h M N : ℝ} {z w : Tagged n}
variable {m l : ℤ} {I J : Flow n} {η ξ : Face n} {p q u v : ℝ}
variable {o : Site n} {b : ℝ} {T : Tagged n → ℂ}

structure Bound (s h : ℝ) (j : ℕ) (X : Label n) (P : Packet n) (N : ℝ) : Prop where
  nonneg : 0 ≤ N
  cost : ∀ ⦃T M⦄, Guard s h j X T M → ‖act P T‖ ≤ M*N

variable {P Q : Packet n} {A B : ℝ}

theorem Bound.mono (b : Bound s h j X P A) (he : A ≤ B) : Bound s h j X P B :=
  ⟨b.nonneg.trans he,fun _ _ H => (b.cost H).trans (mul_le_mul_of_nonneg_left he H.nonneg)⟩

theorem Bound.enlarge (b : Bound s h j X P A) (he : X ⊆ Y) : Bound s h j Y P A :=
  ⟨b.nonneg,fun _ _ H => b.cost (H.smaller he)⟩

theorem Bound.atom (h : ℝ) (d : Paid s j X z m I η p q) :
    Bound s h j X (mon z) (chargeFee h j I p q) := by
  refine ⟨(fee_pos ..).le,?_⟩
  intro _ _ H
  rw [act_mon]
  exact H.le d

theorem Bound.unit (s h : ℝ) (j : ℕ) (X : Label n) : Bound s h j X 1 1 := by
  refine ⟨zero_le_one,?_⟩
  intro _ _ H
  rw [act_unit,mul_one]
  exact H.atom

theorem Bound.add (u : Bound s h j X P A) (v : Bound s h j X Q B) :
    Bound s h j X (P+Q) (A+B) := by
  refine ⟨add_nonneg u.nonneg v.nonneg,?_⟩
  intro _ _ H
  rw [act_add,mul_add]
  exact (norm_add_le ..).trans (add_le_add (u.cost H) (v.cost H))

theorem Bound.scale (u : Bound s h j X P A) (c : ℂ) :
    Bound s h j X (c • P) (‖c‖*A) := by
  refine ⟨mul_nonneg (norm_nonneg _) u.nonneg,?_⟩
  intro _ _ H
  rw [act_smul,norm_mul,mul_left_comm _ ‖c‖]
  exact mul_le_mul_of_nonneg_left (u.cost H) (norm_nonneg _)

theorem Bound.zero (s h : ℝ) (j : ℕ) (X : Label n) : Bound s h j X 0 0 := by
  simpa using (Bound.unit s h j X).scale 0

theorem Bound.sum {D : Type} {P : D → Packet n} {A : D → ℝ} {t : Finset D}
    (u : ∀ i ∈ t, Bound s h j X (P i) (A i)) :
    Bound s h j X (∑ i ∈ t, P i) (∑ i ∈ t, A i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Bound.zero s h j X
  | @insert i t hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (u i (mem_insert_self ..)).add (ih fun z hz => u _ (mem_insert_of_mem hz))

theorem Regular.freeze (ht : Regular T) (P : Packet n) :
    Regular (fun w => act P (fun z => T (z+w))) := by
  induction P using packet_induction with
  | atom z =>
    simp only [act_mon]
    exact fun m u => (ht (z.1+m) _).comp ((analyticAt_const (v:=z.2)).add analyticAt_id)
  | add P Q ih ik => simp only [act_add]; exact ih.add ik
  | scale c P ih => simp only [act_smul]; exact ih.scale c

theorem Guard.integrate (H : Guard s h j (X∪Y) T M) (hf : Far (apart j) X Y)
    (u : Bound s h j X P A) :
    Guard s h j Y (fun w => act P (fun z => T (z+w))) (M*A) := by
  refine ⟨H.regular.freeze P,mul_nonneg H.nonneg u.nonneg,?_⟩
  intro z m I η p q d
  rw [mul_right_comm]
  exact u.cost (H.freeze hf d)

theorem Bound.mul (u : Bound s h j X P A) (v : Bound s h j Y Q B)
    (hf : Far (apart j) X Y) : Bound s h j (X∪Y) (P*Q) (A*B) := by
  refine ⟨mul_nonneg u.nonneg v.nonneg,?_⟩
  intro _ _ H
  rw [act_mul,← mul_assoc]
  exact v.cost (H.integrate hf u)

end Test
end Plaquette
