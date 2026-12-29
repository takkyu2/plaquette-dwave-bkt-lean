module

public import Plaquette.JetPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Use a separate integer to keep the total charge. At fixed integer, continuation tests on the complex charge variables are entire. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Test
open Height

variable {n : ℕ}

abbrev Z (n : ℕ) := Site n → ℂ
abbrev Tagged (n : ℕ) := ℤ × Z n

def pack (x y : Face n) : Z n := fun i => (x i:ℂ) + (y i:ℂ)*Complex.I
def tag (m : ℤ) (x y : Face n) : Tagged n := (m,pack x y)
def Regular (T : Tagged n → ℂ) := ∀ m : ℤ, Entire (fun u => T (m,u))

theorem pack_zero (n : ℕ) : pack (0:Face n) 0 = 0 := by funext i; simp [pack]

theorem pack_add (x y u v : Face n) : pack (x+u) (y+v) = pack x y + pack u v := by
  funext i; simp [pack]; ring

theorem pack_sub (x y u v : Face n) : pack (x-u) (y-v) = pack x y - pack u v := by
  funext i; simp [pack]; ring

theorem pack_neg (x y : Face n) : pack (-x) (-y) = -(pack x y) := by
  funext i; simp [pack]; ring

theorem pack_scale (x y : Face n) (t : ℝ) : pack (t • x) (t • y) = (t:ℂ) • pack x y := by
  funext i; simp [pack]; ring

theorem pack_complex (x y : Face n) (t : ℂ) :
    pack (t.re • x - t.im • y) (t.im • x + t.re • y) = t • pack x y := by
  funext i
  apply Complex.ext <;> simp [pack]; ring

theorem pack_inj {x y u v : Face n} (h : pack x y = pack u v) : x = u ∧ y = v := by
  exact ⟨funext fun i => by simpa [pack] using congrArg Complex.re (congrFun h i),
    funext fun i => by simpa [pack] using congrArg Complex.im (congrFun h i)⟩

theorem tag_add (m k : ℤ) (x y u v : Face n) :
    tag (m+k) (x+u) (y+v) = tag m x y + tag k u v := by
  rw [tag,tag,tag,pack_add]
  rfl

theorem tag_neg (m : ℤ) (x y : Face n) : tag (-m) (-x) (-y) = -tag m x y := by
  rw [tag,tag,pack_neg]
  rfl

theorem tag_zero (n : ℕ) : tag 0 (0:Face n) 0 = 0 := by rw [tag,pack_zero]; rfl

theorem tagged (u : Tagged n) : ∃ (m : ℤ) (x y : Face n), u = tag m x y := by
  refine ⟨u.1,fun i => (u.2 i).re,fun i => (u.2 i).im,?_⟩
  exact Prod.ext rfl (funext fun i => (Complex.re_add_im (u.2 i)).symm)

end Test
end Plaquette
