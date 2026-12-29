module

public import Plaquette.AllocSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Local errors replace all Gaussian weights on their marked set. They factor as soon as their sets are far apart. -/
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

namespace Coat
open Pool Coarse.Choices Harmonic Filter Topology
variable {a z t l d ε : ℝ} {i N M : ℕ} {w : Winding} {π₀ : Picture n}

abbrev Part (n : ℕ) := Finset (Bond n)
abbrev Errors (n : ℕ) := Part n → Current n → ℝ
abbrev Tile (n : ℕ) := Part n × Current n × Current n
abbrev Book (n : ℕ) := AddMonoidAlgebra ℝ (Current n)

def near (n : ℕ) := graph (reach 0) (seats (n:=n))
def pieces (n : ℕ) := zones (near n) univ
def shell (r : Tile n) := region seats r.1
def load (r : Tile n) := r.2.1 + r.2.2
def store (F : Errors n) (G : ℤ → ℝ) (r : Tile n) : ℝ :=
  F r.1 r.2.1 * ∏ x ∈ r.1, G (r.2.2 x)

def Inputs (F : Errors n) :=
  F ∅ 0 = 1 ∧ ∀ (A B : Part n), Apart (near n) A B → ∀ (u v : Current n),
    On A u → On B v → F (A∪B) (u+v) = F A u * F B v

def tagged (F : Errors n) (G : ℤ → ℝ) (r : Tile n) : Book n :=
  AddMonoidAlgebra.single (load r) (store F G r)

def record (N M : ℕ) (F : Errors n) (G : ℤ → ℝ) (A : Part n) : Book n :=
  ∑ u ∈ box A N, ∑ v ∈ box A M, tagged F G (A,u,v)

variable {F H : Errors n} {G : ℤ → ℝ} {A B : Part n} {u v b c : Current n}

theorem Inputs.tag (hf : Inputs F) (h : Apart (near n) A B)
    (hu : On A u) (hv : On B v) (hb : On A b) (hc : On B c) (G : ℤ → ℝ) :
    tagged F G (A∪B,u+v,b+c) = tagged F G (A,u,b) * tagged F G (B,v,c) := by
  have ha : ∏ e ∈ A, G ((b+c) e) = ∏ e ∈ A, G (b e) :=
    prod_congr rfl fun e he => by simp [hc e (disjoint_left.mp h.disjoint he)]
  have hd : ∏ e ∈ B, G ((b+c) e) = ∏ e ∈ B, G (c e) :=
    prod_congr rfl fun e he => by simp [hb e (disjoint_left.mp h.disjoint.symm he)]
  simp only [tagged,load,store,AddMonoidAlgebra.single_mul_single,hf.2 A B h _ _ hu hv,
    prod_union h.disjoint,ha,hd]
  congr 1 <;> ac_rfl

theorem Inputs.factor (hf : Inputs F) (G : ℤ → ℝ) (N M : ℕ) :
    Factor (near n) univ (record N M F G) := by
  refine ⟨by simp [record,tagged,store,load,hf.1,AddMonoidAlgebra.one_def],?_⟩
  intro A _ B _ h
  rw [record,box_sum h.disjoint]
  simp_rw [box_sum h.disjoint]
  rw [record,record,sum_mul]
  refine sum_congr rfl fun u hu => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v hv => ?_
  rw [sum_mul_sum]
  exact sum_congr rfl fun b hb => sum_congr rfl fun c hc =>
    hf.tag h (mem_box.mp hu).1 (mem_box.mp hv).1 (mem_box.mp hb).1 (mem_box.mp hc).1 G

end Coat

end Seed
end Plaquette
