module

public import Plaquette.Across
public import Plaquette.Deformation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Arbitrary spectator coefficients on directed boundary hoppings.
They include real scalar couplings and the real matrices for complex
numbers arising in a Cauchy bound. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Square
open Tensor
set_option synthInstance.maxSize 4096

variable {n r m q : ℕ} {τ : Type} [Fintype τ] [DecidableEq τ]
    {f : Amplify (Space n r m) τ} {S : Sq τ} {c : ℝ}

structure Scalar (f : Amplify (Space n r m) τ) (S : Sq τ) (c : ℝ) : Prop where
  bound : Bound S c
  nonneg : 0 ≤ c
  central : ∀ A, Commute S (f.op A)

theorem scalar_one (f : Amplify (Space n r m) τ) : Scalar f 1 1 where
  bound := Bound.one
  nonneg := zero_le_one
  central := fun _ => Commute.one_left _

theorem Scalar.tr (h : Scalar f S c) : Scalar f Sᵀ c where
  bound := h.bound.transpose
  nonneg := h.nonneg
  central := by
    intro A
    have ht := congrArg Matrix.transpose (h.central Aᵀ).eq.symm
    rwa [transpose_mul,transpose_mul,f.adj,transpose_transpose] at ht

theorem Scalar.out (h : Scalar f S c) (e : Bond n) (z : Face r m)
    (j : Local.Orb) (p : Orb r m) (s : Bool) :
    Across f e (S * f.op (hop order (tip e,p,s) (place e.1 z j))) c := by
  let V := hop order (tip e,p,s) (place e.1 z j)
  refine Across.atom ((h.bound.mul (f.bound (hop_bound _ _ _)) h.nonneg zero_le_one).mono
    (le_of_eq (mul_one _))) ?_ z ?_
  · intro x hy hz w A
    refine (h.central _).mul_left ?_
    exact (Wedge.off_commute (place x w) (far hz w p s)
      (separate (by exact fun k => hy (congrArg Prod.fst k)) _) A).map f.op
  · intro l
    let P := Wedge.embed (place e.1 z) (Local.low l)
    change f.op P * (S * f.op V) * f.op P = 0
    rw [← mul_assoc,← (h.central P).eq,mul_assoc S,mul_assoc S,
      ← map_mul,← map_mul,Local.high_hit _ _ _ (far (tip_ne e) z p s),map_zero,
      mul_zero]

def halfBudget (m q : ℕ) (g lam : ℝ) :=
  Fintype.card (Channel m q) * (2 * |lam * weak m g|)

theorem Scalar.move (h : Scalar f S c) (e : Bond n)
    (g lam : ℝ) (d : Channel m q) :
    Across f e (S * f.op (Plaquette.move e.1 (tip e)
      (wire (lam * weak m g) (wallAlong r e.2) none d))) (2 * |lam * weak m g| * c) := by
  rcases d with ⟨a,b,i,j⟩
  unfold Plaquette.move
  rw [map_smul,Matrix.mul_smul,map_sum,Finset.mul_sum]
  simp only [wire]
  have ht (s : Bool) := h.out e (wallAlong r e.2,a) (Local.slot j s) (none,mate a b i,j) s
  simp only [place_eq] at ht
  exact ((Across.sum_const ht).smul (-(lam*weak m g))).mono
    (by rw [abs_neg,Fintype.card_bool]; push_cast; exact le_of_eq (by ring))

theorem Scalar.transfer (h : Scalar f S c) (e : Bond n)
    (q : ℕ) (U d g lam μ : ℝ) :
    Across f e (S * f.op (Plaquette.transfer (model r m q U d g lam μ) e))
      (halfBudget m q g lam * c) := by
  rw [Plaquette.transfer,map_sum,Finset.mul_sum]
  exact (Across.sum_const (fun j : Channel m q => h.move e g lam j)).mono
    (le_of_eq (by simp only [halfBudget,mul_assoc]))

theorem transfer_across (f : Amplify (Space n r m) τ) (e : Bond n)
    (q : ℕ) (U d g lam μ : ℝ) :
    Across f e (f.op (Plaquette.transfer (model r m q U d g lam μ) e))
      (halfBudget m q g lam) := by
  simpa only [one_mul,mul_one] using (scalar_one f).transfer e q U d g lam μ

end Square
end Plaquette
