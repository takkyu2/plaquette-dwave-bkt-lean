module

public import Plaquette.FluxSign
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Cartesian Hamiltonian before any choice of half-box. Internal hopping
has the staggered sign p and the inter-cell links use s_i. -/
@[expose] public section
noncomputable section
open Matrix NormedSpace Finset
open scoped Matrix.Norms.Operator
namespace Plaquette
namespace Crystal
open Mirror

abbrev Modes (n d : ℕ) (A : Type) := Grid n d × A

structure UnitCell (A P E : Type) where
  onsite : P → A × A
  localEdge : E → A × A
  amplitude : E → ℝ

variable {n d : ℕ} {A P E : Type} [Fintype A] [DecidableEq A] [Fintype P] [Fintype E]
  (u : UnitCell A P E)

def home (x : Grid n d) : Op (Modes n d A) :=
  (∑ p, hub (x,(u.onsite p).1) (x,(u.onsite p).2)) +
    ∑ i, (paint x * u.amplitude i) •
      corrHop (x,(u.localEdge i).1) (x,(u.localEdge i).2)

def near (A : Type) [Fintype A] [DecidableEq A] (g : ℝ) (i : Fin n) (x : Grid n d) :=
  ∑ v : A, (g * direction i x) • corrHop (step i x,v) (x,v)

def plain (u : UnitCell A P E) (g : ℝ) (n d : ℕ) : Op (Modes n d A) :=
  -((∑ x, home u x) + ∑ i, ∑ x, near A g i x)

def thread (a : Fin n) (b : Cycle d) (i : Fin n) (x : Grid n d) : ℝ :=
  if i = a ∧ x a + 1 = b then 1/2 else 0

def drive (A : Type) [Fintype A] [DecidableEq A] (g : ℝ)
    (a : Fin n) (b : Cycle d) (θ : ℝ) (i : Fin n) (x : Grid n d) :=
  ∑ v : A, bond (step i x,v) (x,v) (g * direction i x) (thread a b i x) θ

def H (g : ℝ) (a : Fin n) (b : Cycle d) (θ : ℝ) :=
  -(liftR (∑ x : Grid n d, home u x) + ∑ i, ∑ x, drive A g a b θ i x)

def Z (g β : ℝ) (a : Fin n) (b : Cycle d) (θ : ℝ) :=
  (exp ((-β) • H u g a b θ)).trace

variable (g : ℝ) (a : Fin n) (b : Cycle d) (θ : ℝ)

omit [Fintype P] [Fintype E] in
theorem untwist (i j : A) (t k θ : ℝ) (h : k = 0 ∨ θ = 0) :
    bond i j t k θ = liftR (t • corrHop i j) := by
  rcases h with rfl|rfl <;>
    simp only [bond,corrHop,neg_zero,phase_zero,phase_at_zero,one_smul,smul_add,
      liftR_add,liftR_smul]

theorem drive_off (i : Fin n) (x : Grid n d) (h : thread a b i x = 0 ∨ θ = 0) :
    drive A g a b θ i x = liftR (near A g i x) := by
  simp only [near,drive,untwist _ _ _ _ _ h,liftR_sum]

theorem liftR_neg {I : Type} (X : Tensor.Sq I) : liftR (-X) = -liftR X := by ext; simp

theorem at_zero : H u g a b 0 = liftR (plain u g n d) := by
  simp only [H,plain,fun i x => drive_off (A := A) g a b 0 i x (.inr rfl),
    liftR_neg,liftR_add,liftR_sum]

def transversePart (x : Grid n d) :=
  home u x + ∑ i : Trans a, near A g i.val x

theorem split_H : H u g a b θ =
    -(liftR (∑ x : Grid n d, transversePart u g a x) + ∑ x, drive A g a b θ a x) := by
  rw [H,split_axis a]
  have he (i : Trans a) (x : Grid n d) :
      drive A g a b θ i.val x = liftR (near A g i.val x) :=
    drive_off _ _ _ _ _ _ (.inl (ite_eq_right (fun h => i.property h.1)))
  simp only [he,transversePart,sum_add_distrib,liftR_add,liftR_sum]
  rw [sum_comm (f := fun (x : Grid n d) (i : Trans a) =>
    liftR (near A g i.val x))]
  abel

end Crystal
end Plaquette
