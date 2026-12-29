module

public import Plaquette.RoseBrief
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Moving either endpoint of a two-point function to another plane. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

open Crystal Canopy
variable {n d : ℕ} {T : Type} [DecidableEq T] [Fintype T] {r : T → T}
    {a : Fin n} {b : Cycle d} {A : Pair T}
variable {τ α : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ]
    {H : α → Sq τ} {l : List α} {F : Grid n d × T → Duo τ α} {D Z : ℝ}
    {S : Type} [Fintype S] {U : S → Pair T}
open Mirror
open Flow (length length_pos)

variable {P Y B w : ℝ} {φ : Form (Grid n d × T)}

variable {I : Type} [Fintype I] [DecidableEq I] {V : Planes I d} {ψ : Form I}

def probe (ψ : Form I) (V : Planes I d) (i j : Cycle d) (e : Bool) :=
  ψ (act (V i e) * act (V j e))

theorem Test.move (h : Test ψ V B w) (i j k : Cycle d) (e : Bool) :
    probe ψ V i j e ≤ probe ψ V i k e + B*w := by
  have he := h.two (h.unit i) (h.diff j k) e e
  rw [Pi.sub_apply,map_sub,mul_sub,map_sub,one_mul] at he
  rw [probe,probe,add_comm]
  exact sub_le_iff_le_add.mp (le_trans (le_abs_self _) he)

theorem Test.both (h : Test ψ V B w) (i j m k : Cycle d) (e : Bool) :
    probe ψ V i j e ≤ probe ψ V m k e + 2*(B*w) := by
  have he := h.two (h.diff i m) (h.unit k) e e
  rw [Pi.sub_apply,map_sub,sub_mul,map_sub,mul_one] at he
  have hf := h.move i j k e
  unfold probe at hf ⊢
  linarith only [hf,(abs_le.mp he).2]

def mean (V : Planes I d) (e : Bool) := (length d)⁻¹ • (∑ i, V i e)

theorem Test.average (h : Test ψ V B w) (i j : Cycle d) (e : Bool) :
    ψ (act (mean V e) * act (mean V e)) ≤ probe ψ V i j e + 2*(B*w) := by
  have he := sum_le_sum (s:=univ) fun u _ => sum_le_sum (s:=univ) fun v _ => h.both u v i j e
  simp only [mean,map_smul,map_sum,smul_mul_assoc,mul_smul_comm,smul_eq_mul]
  rw [Finset.sum_mul,map_sum]
  simp only [Finset.mul_sum,map_sum]
  simp only [probe,sum_const,card_univ,nsmul_eq_mul,Flow.length_card] at he
  have ht := length_pos d
  simp only [← Finset.mul_sum]
  rw [inv_mul_le_iff₀ ht,inv_mul_le_iff₀ ht]
  exact he

end Rose
end Surface
end Plaquette
