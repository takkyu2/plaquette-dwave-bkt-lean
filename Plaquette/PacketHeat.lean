module

public import Plaquette.PacketNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Heat on finite exponential sums and the zero mode evaluation as dual operations. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Test
open Height

variable {n : ℕ} {X Y : Label n} {a j k : ℕ} {s h M N : ℝ} {z w : Tagged n}
variable {m l : ℤ} {I J : Flow n} {η ξ : Face n} {p q u v : ℝ}
variable {o : Site n} {b : ℝ} {T : Tagged n → ℂ}

variable {P Q : Packet n} {A B : ℝ}

def diagon (f : Tagged n → ℂ) := collect fun z => f z • mon z
def evolve (C : Height.Op n) := diagon (cook C)

theorem diagon_unit (f : Tagged n → ℂ) (z : Tagged n) :
    diagon f (mon z) = f z • mon z := collect_mon _ _

theorem diagon_test (f : Tagged n → ℂ) (P : Packet n) (T : Tagged n → ℂ) :
    act (diagon f P) T = act P (fun z => f z*T z) := by
  induction P using packet_induction with
  | atom z => rw [diagon_unit,act_smul,act_mon,act_mon]
  | add P Q ih ik => rw [map_add,act_add,act_add,ih,ik]
  | scale c P ih => rw [map_smul,act_smul,act_smul,ih]

theorem evolve_unit (C : Height.Op n) (z : Tagged n) :
    evolve C (mon z) = cook C z • mon z := diagon_unit _ _

theorem evolve_test (C : Height.Op n) (P : Packet n) (T : Tagged n → ℂ) :
    act (evolve C P) T = act P (fun z => cook C z*T z) := diagon_test ..

theorem Bound.evolve (d : Bound s h j X P A) (hj : j ≤ k) :
    Bound s h k X (evolve (part n j k) P) A := by
  refine ⟨d.nonneg,?_⟩
  intro _ _ H
  rw [evolve_test]
  exact d.cost (H.extend hj)

theorem Bound.close (d : Bound s h j X P A) (hh : 0 ≤ h) :
    ‖act P (finish j)‖ ≤ A := by
  simpa only [one_mul] using d.cost (final_guard s hh j X)

theorem cook_sum {C D : Height.Op n} (hC : C.IsSymm) (hD : D.IsSymm)
    (z : Tagged n) : cook (C+D) z = cook C z * cook D z := by
  obtain ⟨m,x,y,rfl⟩ := tagged z
  rw [cook_eq (hC.add hD),cook_eq hC,cook_eq hD,heat_join]

theorem cook_origin (C : Height.Op n) : cook C 0 = 1 := by
  simp [cook,quadratic]

theorem evolve_one (C : Height.Op n) : evolve C 1 = 1 := by
  rw [← mon_zero n,evolve_unit,cook_origin,one_smul]

theorem evolve_sum {C D : Height.Op n} (hC : C.IsSymm) (hD : D.IsSymm) (P : Packet n) :
    evolve D (evolve C P) = evolve (C+D) P := by
  induction P using packet_induction with
  | atom z => rw [evolve_unit,map_smul,evolve_unit,evolve_unit,cook_sum hC hD,smul_smul]
  | add _ _ ih ik => rw [map_add,map_add,map_add,ih,ik]
  | scale _ _ ih => rw [map_smul,map_smul,map_smul,ih]

theorem finish_cook (j k : ℕ) (z : Tagged n) :
    finish j z = cook (part n j k) z * finish k z := by
  unfold finish
  split
  · rw [← cook_sum (part_symm ..) (stock_symm ..),part,stock,stock,
      show reg n k - reg n j + (inverseL n - reg n k) = inverseL n - reg n j by abel]
  rw [mul_zero]

theorem exact_evolve (j k : ℕ) (P : Packet n) :
    act (evolve (part n j k) P) (finish k) = act P (finish j) := by
  rw [evolve_test,show (fun z : Tagged n => cook (part n j k) z * finish k z) =
    finish j from (funext (finish_cook j k)).symm]

end Test
end Plaquette
