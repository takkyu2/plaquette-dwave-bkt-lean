module

public import Plaquette.InitialWord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Multiplicativity of the first integral and the current penalty across separated initial supports. -/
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

variable {w v : Word n}

variable (g : Local X w) (a : Local Y v) (hd : Far (reach 0) X Y)

theorem real_add (s : ℝ) (I J : Flow n) :
    realLetter s (I+J) = realLetter s I + realLetter s J := smul_add ..
theorem imag_add (s : ℝ) (m k : Site n → ℤ) :
    imagLetter s (m+k) = imagLetter s m + imagLetter s k := by
  rw [imagLetter,cast_add,smul_add];rfl

include g
theorem Local.reach (s : ℝ) : Reaches X (margin 0) (realLetter s w.1) :=
  fun i => (g.real i).smul _
theorem Local.lives (s : ℝ) : Lives X (margin 0) (imagLetter s w.2) := g.imag.smul _

include a hd

theorem sparse_cost : Height.cost (w.1+v.1) = Height.cost w.1 + Height.cost v.1 := by
  have ht := g.real.zero a.real hd (by decide)
  rw [Height.cost,Height.cost,Height.cost,edge_add,add_edge,add_edge,edge_comm v.1 w.1,ht,
    zero_add,add_zero]

theorem sparse_bare (s : ℝ) (I : Flow n) (φ : Face n) :
    bare s I φ (w.1+v.1) (w.2+v.2) = bare s I φ w.1 w.2 * bare s I φ v.1 v.2 := by
  rw [bare,bare,bare,← Complex.exp_add,sparse_cost g a hd,add_edge,cast_add,add_dotProduct]
  congr 1;push_cast;ring

theorem sparse_letter (s : ℝ) (I : Flow n) (φ : Face n) :
    letter s I φ (w+v) = letter s I φ w * letter s I φ v := by
  rw [letter,letter,letter,key_add,smul_mul_assoc,mul_smul_comm,mon_mul,smul_smul]
  congr 1
  simp only [gasTerm,Prod.fst_add,Prod.snd_add,sparse_bare g a hd,real_add,imag_add]
  rw [Far.heat (g.reach s) (a.reach s) (g.lives s) (a.lives s) hd (reg_local ..)
    (reg_symm ..) (by decide)]
  ring

end Seed
end Plaquette
