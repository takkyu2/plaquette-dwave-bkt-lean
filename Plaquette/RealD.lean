module

public import Plaquette.OnSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The oriented physical d-wave source. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem square_holes (e : Orb ↪ ι) (i j : Fin 4) :
    (install e true).atSite (singlet Fin.val (slot i) (slot j)) =
      -(singlet order (fun σ => e (slot i σ)) (fun σ => e (slot j σ)))ᵀ := by
  have hh (k : Orb) : (install e true).atSite (create Fin.val k) = (create order (e k))ᵀ :=
    install_down e true k
  have hf (a b : ι) : (create order a)ᵀ * (create order b)ᵀ =
      -((create order b)ᵀ * (create order a)ᵀ) := by
    have ht := congrArg Matrix.transpose (car_pp order order_injective b a)
    rw [transpose_add,transpose_mul,transpose_mul,transpose_zero] at ht
    exact eq_neg_of_add_eq_zero_left ht
  rw [singlet,singlet,map_add,map_mul,map_mul,hh,hh,hh,hh,transpose_add,
    transpose_mul,transpose_mul,hf,hf (e (slot j false)),← neg_add]

theorem install_pair (e : Orb ↪ ι) (p : Bool) :
    (install e p).plusD p = D order (fun i σ => e (slot i σ)) := by
  rw [Rep.plusD,alignedD,pairD]
  cases p
  · have he (k : Orb) : (install e false).atSite (create Fin.val k) = create order (e k) :=
      install_up e false k
    simp only [Bool.false_eq_true,ite_false,D,map_smul,map_sum,singlet,map_add,map_mul,he]
  · rw [ite_eq_left rfl,map_neg,Rep.tr]
    simp only [D,map_smul,map_sum,square_holes,transpose_smul,transpose_sum,
      transpose_neg,transpose_transpose,smul_neg,sum_neg_distrib,neg_neg]

end Lattice
end Plaquette
