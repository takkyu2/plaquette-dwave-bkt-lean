module

public import Plaquette.NeutralFee
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Finite exponential sums with complex amplitudes. Multiplication is convolution in the total charge and in every local charge. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Test
open Height

variable {n : ℕ} {X Y : Label n} {a j k : ℕ} {s h M N : ℝ} {z w : Tagged n}
variable {m l : ℤ} {I J : Flow n} {η ξ : Face n} {p q u v : ℝ}
variable {o : Site n} {b : ℝ} {T : Tagged n → ℂ}

abbrev Packet (n : ℕ) := AddMonoidAlgebra ℂ (Tagged n)

def mon (z : Tagged n) : Packet n := AddMonoidAlgebra.single z 1

theorem mon_zero (n : ℕ) : mon (0:Tagged n) = 1 := rfl

theorem mon_mul (z w : Tagged n) : mon z * mon w = mon (z+w) := by
  rw [mon,mon,AddMonoidAlgebra.single_mul_single,one_mul,mon]

@[elab_as_elim]
theorem packet_induction {motive : Packet n → Prop} (P : Packet n)
    (atom : ∀ z : Tagged n, motive (mon z))
    (add : ∀ P Q : Packet n, motive P → motive Q → motive (P+Q))
    (scale : ∀ (c : ℂ) (P : Packet n), motive P → motive (c • P)) : motive P :=
  AddMonoidAlgebra.induction_on P atom add scale

def collect {W : Type} [AddCommMonoid W] [Module ℂ W] (T : Tagged n → W) :
    Packet n →ₗ[ℂ] W where
  toFun P := Finsupp.linearCombination ℂ T P.coeff
  map_add' P Q := by simp
  map_smul' c P := by simp

theorem collect_mon {W : Type} [AddCommMonoid W] [Module ℂ W] (T : Tagged n → W) (z : Tagged n) :
    collect T (mon z) = T z := by simp [collect,mon]

theorem collect_unit {W : Type} [AddCommMonoid W] [Module ℂ W] (T : Tagged n → W) :
    collect T 1 = T 0 := collect_mon T _

def act (P : Packet n) : (Tagged n → ℂ) →ₗ[ℂ] ℂ where
  toFun T := collect T P
  map_add' T U := by
    induction P using packet_induction with
    | atom z => simp [collect_mon]
    | add P Q ih ik => simp only [map_add,ih,ik]; ring
    | scale c P ih => simp [ih,mul_add]
  map_smul' c T := by
    induction P using packet_induction with
    | atom z => simp [collect_mon]
    | add P Q ih ik => simp [ih,ik,mul_add]
    | scale d P ih => simp [ih,mul_left_comm]

theorem act_mon (z : Tagged n) (T : Tagged n → ℂ) : act (mon z) T = T z := collect_mon ..
theorem act_unit (T : Tagged n → ℂ) : act 1 T = T 0 := collect_unit _
theorem act_add (P Q : Packet n) (T : Tagged n → ℂ) : act (P+Q) T = act P T + act Q T :=
  map_add (collect T) P Q
theorem act_sub (P Q : Packet n) (T : Tagged n → ℂ) : act (P-Q) T = act P T - act Q T :=
  map_sub (collect T) P Q
theorem act_smul (c : ℂ) (P : Packet n) (T : Tagged n → ℂ) :
    act (c • P) T = c * act P T := map_smul (collect T) c P

theorem act_mul (P Q : Packet n) (T : Tagged n → ℂ) :
    act (P*Q) T = act Q (fun w => act P (fun z => T (z+w))) := by
  induction Q using packet_induction with
  | add Q R ih ik => rw [mul_add,act_add,ih,ik,act_add]
  | scale c Q ih => rw [mul_smul_comm,act_smul,ih,act_smul]
  | atom w =>
    rw [act_mon w]
    induction P using packet_induction with
    | atom z => rw [mon_mul,act_mon,act_mon]
    | add P Q ih ik => rw [add_mul,act_add,ih,ik,act_add]
    | scale c P ih => rw [smul_mul_assoc,act_smul,ih,act_smul]

end Test
end Plaquette
