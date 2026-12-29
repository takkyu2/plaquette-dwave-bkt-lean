module

public import Plaquette.FirstPull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The two central difference frequencies and their moments as complex linear functionals. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Test
open Height

variable {n : ℕ} {X Y : Label n} {a j k : ℕ} {s h M N : ℝ} {z w : Tagged n}
variable {m l : ℤ} {I J : Flow n} {η ξ : Face n} {p q u v : ℝ}
variable {o : Site n} {b : ℝ} {T : Tagged n → ℂ}

def basis (o : Site n) (i : Bool) := pack (central o i) 0
def moment (o : Site n) (i : Bool) (z : Tagged n) := pairWith (coordinate o i) z.2

theorem moment_regular (o : Site n) (i : Bool) : Regular (moment o i) :=
  fun _ => pair_regular _

theorem moment_tag (o : Site n) (i : Bool) (m : ℤ) (x y : Face n) :
    moment o i (tag m x y) = (dipole o x i:ℂ)+(dipole o y i:ℂ)*Complex.I :=
  pair_value ..

theorem moment_zero (o : Site n) (i : Bool) : moment o i 0 = 0 := by
  simp [moment,pairWith]

theorem moment_neg (o : Site n) (i : Bool) (z : Tagged n) :
    moment o i (-z) = -moment o i z := by
  simp [moment,pairWith,sum_neg_distrib]

theorem charge_split (o : Site n) (z : Tagged n) :
    chargeLead o z = moment o false z • basis o false + moment o true z • basis o true := by
  obtain ⟨m,x,y,rfl⟩ := tagged z
  rw [lead_tag,moment_tag,moment_tag]
  funext i
  simp [leading,headAt,primary,basis,pack]
  ring

theorem slope_regular (T : Tagged n → ℂ) : Regular (slopeAt T) :=
  fun _ u => (fderiv ℂ (neutralPart T) 0).analyticAt u

theorem slope_neg (T : Tagged n → ℂ) (z : Tagged n) : slopeAt T (-z) = -slopeAt T z := by
  simp [slopeAt,lin]

theorem curve_linear {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (F : V → ℂ) (u v : V) (x y : ℂ) :
    curve F (x • u + y • v) =
      x*x*curve F u + y*y*curve F v + x*y*(curve F (u+v) - curve F u - curve F v) := by
  simp only [curve,map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  ring

theorem response_split (o : Site n) (T : Tagged n → ℂ) (z : Tagged n) :
    response o T z =
      let a := curve (neutralPart T) (basis o false);
      let b := curve (neutralPart T) (basis o true);
      let c := curve (neutralPart T) (basis o false + basis o true);
      moment o false z * moment o false z * a +
      moment o true z * moment o true z * b +
      moment o false z * moment o true z * (c-a-b) := by
  rw [response,charge_split,curve_linear]

theorem response_regular (o : Site n) (T : Tagged n → ℂ) : Regular (response o T) := by
  have he := funext (response_split o T)
  rw [he]
  dsimp only
  have f := moment_regular o false
  have g := moment_regular o true
  exact (((f.mul f).mul (.const _ _)).add ((g.mul g).mul (.const _ _))).add
    ((f.mul g).mul (.const _ _))

end Test
end Plaquette
