module

public import Plaquette.ShortChart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Affine moment extraction is independent of the atomic decomposition on a patch embedded in the torus. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}

variable {X Y : Label n} {a b k m j : ℕ} {r s p q : ℝ} {f g : Face n}

variable {o : Site n}
def dipole (o : Site n) (f : Face n) : PairVec := fun i => f ⬝ᵥ coordinate o i

theorem dipole_add (o : Site n) (f g : Face n) :
    dipole o (f+g) = dipole o f + dipole o g := by
  funext i; simp [dipole,add_dotProduct]

theorem dipole_smul (o : Site n) (f : Face n) (t : ℝ) :
    dipole o (t • f) = t • dipole o f := by
  funext i; simp [dipole,smul_dotProduct]

theorem dipole_unit (o : Site n) (a i : Bool) (h : 6 < side n) :
    dipole o (central o a) i = if a = i then 1 else 0 := by
  have hh := (step_near o a).center
  rw [dipole,central,smul_dotProduct,add_dotProduct,
    first_affine _ _ _ _ (by rw [sub_self,R_zero]; omega),
    first_affine _ _ _ _ (by omega),smul_eq_mul]
  ring

theorem recover_moment (o : Site n) (u : PairVec) (h : 6 < side n) :
    dipole o (primary o u) = u := by
  funext i
  have he (a : Bool) : central o a ⬝ᵥ coordinate o i = if a = i then 1 else 0 :=
    dipole_unit _ _ _ h
  simp only [primary,dipole,sum_dotProduct,smul_dotProduct,smul_eq_mul,he,mul_ite,mul_one,
    mul_zero,Finset.sum_ite_eq',mem_univ,ite_true]

theorem AtScale.zero_moment (h : AtScale {o} a r 2 f p)
    (ha : 2*(a+3) < side n) : dipole o f = 0 := by
  induction h with
  | null => funext i; simp [dipole]
  | @atom x hx is hl hu =>
    have hr := hx.center
    obtain _|⟨i,_|⟨j,_|⟨z,is⟩⟩⟩ := is
    · simp at hl
    · simp at hl
    · exact funext fun u => second_affine o x u i j (by omega)
    simp at hu
  | add _ _ ih ik => rw [dipole_add,ih,ik,zero_add]
  | mul _ t ih => rw [dipole_smul,ih,smul_zero]
  | raise _ _ ih => exact ih

theorem AtScale.affine (h : AtScale {o} a r 1 f p) (hr : 0 < r)
    (ha : 4*a+8 < side n) :
    amount (dipole o f) ≤ r*p ∧
    AtScale {o} (2*a+1) r 2 (f-primary o (dipole o f)) ((1+(2*a+1)*r⁻¹)*p) := by
  obtain ⟨u,hu,he⟩ := h.lead hr
  have hd := he.zero_moment (by omega)
  have hv : dipole o (f-primary o u) = dipole o f-dipole o (primary o u) := by
    funext i; simp [dipole,sub_dotProduct]
  rw [hv,recover_moment _ _ (by omega),sub_eq_zero] at hd
  rw [hd]
  exact ⟨hu,he⟩

end Height
end Plaquette
