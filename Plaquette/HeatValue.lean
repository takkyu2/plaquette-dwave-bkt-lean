module

public import Plaquette.SignedGas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Evaluation on literal exponentials of the field. Covariance addition and independence on disconnected supports reduce to scalar algebra. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}


def bil (C : Op n) (x y : Face n) := x ⬝ᵥ (C *ᵥ y)
def quadC (C : Op n) (x y : Face n) : ℂ :=
  (↑((bil C x x-bil C y y)/2:ℝ):ℂ)+(↑(bil C y x):ℂ)*Complex.I

def heat (C : Op n) (x y : Face n) := Complex.exp (quadC C x y)

theorem bil_symm {C : Op n} (h : C.IsSymm) (x y : Face n) : bil C x y = bil C y x := by
  rw [bil,bil,dotProduct_mulVec,← mulVec_transpose,h.eq,dotProduct_comm]

theorem bil_smul (a b : ℝ) (C : Op n) (x y : Face n) :
    bil C (a • x) (b • y) = a*b*bil C x y := by
  rw [bil,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,mul_assoc,bil]

theorem bil_split (A B : Op n) (x y : Face n) : bil (A+B) x y = bil A x y + bil B x y := by
  rw [bil,add_mulVec,dotProduct_add]; rfl

theorem heat_join (A B : Op n) (x y : Face n) : heat (A+B) x y = heat A x y * heat B x y := by
  unfold heat quadC
  rw [← Complex.exp_add,bil_split,bil_split,bil_split]
  congr 1
  push_cast
  ring

theorem heat_norm (C : Op n) (x y : Face n) :
    ‖heat C x y‖ = Real.exp ((bil C x x - bil C y y)/2) := by
  rw [heat,quadC,Complex.norm_exp,Complex.add_re,Complex.ofReal_re,
    Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero]

theorem bil_orth {C : Op n} (x y u v : Face n) (hx : bil C x v = 0) (hu : bil C u y = 0) :
    bil C (x+u) (y+v) = bil C x y + bil C u v := by
  unfold bil at *
  rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,hx,hu,add_zero,zero_add]

def Remote (C : Op n) (x y u v : Face n) :=
  bil C x u = 0 ∧ bil C x v = 0 ∧ bil C y u = 0 ∧ bil C y v = 0

theorem heat_factor {C : Op n} (h : C.IsSymm) {x y u v : Face n} (hr : Remote C x y u v) :
    heat C (x+u) (y+v) = heat C x y * heat C u v := by
  obtain ⟨hu,hv,hu',hv'⟩ := hr
  unfold heat quadC
  rw [← Complex.exp_add,bil_orth x x u u hu ((bil_symm h ..).trans hu),
    bil_orth y y v v hv' ((bil_symm h ..).trans hv'),
    bil_orth y x v u hu' ((bil_symm h ..).trans hv)]
  congr 1
  push_cast
  ring

theorem heat_zero (C : Op n) : heat C 0 0 = 1 := by simp [heat,quadC,bil]

theorem heat_void (x y : Face n) : heat 0 x y = 1 := by simp [heat,quadC,bil]

end Height
end Plaquette
