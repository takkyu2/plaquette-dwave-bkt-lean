module

public import Plaquette.BasicStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Read the new tensor from the isolated-root contributions. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d a : ℕ} {X Y Z₀ : Label n} {s h M N W b : ℝ}
    {P Q : Packet n} {o : Site n}
variable {α : Type} {G H J : Contact α} {A B C D E U V : Finset α} {x y : α}
    {X₀ Y₀ : α → Label n} {p u : α → Packet n} {w : α → ℂ} {m v : α → ℝ}

variable {F K L : Batch n} {q w₀ : Label n → ℝ} {r t₀ p₀ : ℝ} {t : ℂ}


def axisWeight (j k : ℕ) (F : Batch n) (i l : Bool) (X : Label n) (o : Site n) :=
  share X * amplitude (roll j k (F X)) o i l

def tensor (j k : ℕ) (F : Batch n) (o : Site n) (i l : Bool) :=
  atSite j (axisWeight j k F i l) o

theorem axisStripe (j k : ℕ) (t : ℂ) (o : Site n) :
    ∑ X ∈ labels n j, funded j (fun X _ => share X • stripe k t X) X o =
      mode k t o := by
  rw [sum_eq_single_of_mem _ (one_label j o)]
  · simp [funded,valid_self,stripe,share]
  intro X _ hx
  by_cases hv : valid j X o
  · have he : ¬ ∃ v, X = {v} := by
      rintro ⟨v,rfl⟩
      exact hx (congrArg (fun x => ({x}:Label n)) (mem_singleton.mp hv.2).symm)
    simp [funded,hv,stripe,single_nil _ he]
  simp [funded,hv]

theorem direction_split (j k : ℕ) (F : Batch n) (t : ℂ) (o : Site n) :
    (basic j k F t).direction j o =
      tensor j k F o false false • pulse (basis o false) +
      tensor j k F o true true • pulse (basis o true) +
      tensor j k F o false true • Test.cross o + mode k t o := by
  rw [← axisStripe j k t o]
  simp only [Plan.direction,tensor,atSite,sum_smul,← sum_add_distrib]
  refine sum_congr rfl fun X _ => ?_
  by_cases hx : valid j X o
  · simp only [funded,ite_eq_left hx,basic,alloc,project,axisWeight,smul_add,smul_smul]
  simp [funded,hx]

def changeT (j k : ℕ) (F : Batch n) :=
  (tensor j k F 0 false false).re * Test.factor k 0 (n:=n) false

structure Isotropic (j k : ℕ) (F : Batch n) : Prop where
  off : ∀ o, tensor j k F o false true = 0
  equal : ∀ o i, tensor j k F o i i = tensor j k F 0 false false
  real : ((tensor j k F 0 false false).re:ℂ) = tensor j k F 0 false false
  same : ∀ (o : Site n) i, Test.factor k o i = Test.factor k (0:Site n) false

theorem Isotropic.direction (g : Isotropic j k F) (t : ℂ) :
    (basic j k F t).direction j = mode k ((changeT j k F:ℂ)+t) := by
  funext o
  rw [direction_split,g.off,zero_smul,add_zero,g.equal o false,g.equal o true,mode,mode,
    add_smul,changeT,Complex.ofReal_mul,g.real,marginal,smul_add]
  have hu : (Test.factor k (0:Site n) false:ℂ) ≠ 0 := by
    exact_mod_cast (factor_pos ..).ne'
  simp only [axis,g.same o false,g.same o true,smul_add,smul_smul,mul_assoc,mul_inv_cancel₀ hu,mul_one]

theorem Isotropic.next (g : Isotropic j k F) (t : ℂ) :
    (basic j k F t).next j k =
    family k (remainder j k F t) ((changeT j k F:ℂ)+t) := by
  rw [basic_next,g.direction]; rfl

end Coarse
end Plaquette
