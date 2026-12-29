module

public import Plaquette.Spin
public import Plaquette.Molecule
public import Plaquette.Upper
public import Plaquette.Wedge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-! The B₁ pair has charge two and commutes with both ladder operators of total spin. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Iris
open Matrix
set_option synthInstance.maxSize 4096
variable {n r m q : ℕ}

def action (b : Bool) (j : Fin 4) : Fin 4 := if b then j+1 else 1-j
def parity (b : Bool) : ℝ := if b then -1 else 1

def Singlet :=
  ∀ {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] (v : X → Bool → I),
    (∀ x y s t, v x s = v y t → x = y ∧ s = t) →
    (∀ i j : I, create order i * create order j + create order j * create order i = 0 ∧
      (create order i)ᵀ * create order j + create order j * (create order i)ᵀ =
        if i = j then 1 else 0) ∧
    ∀ (u : Fin 4 → X) (b : Bool),
      let A := D order (v ∘ u)
      Commute (∑ x, hop order (v x b) (v x (!b))) A ∧
      (∀ s t, A s t ≠ 0 → s.card = t.card + 2) ∧
      D order (fun i => v (u (action b i))) = parity b • A

def Character {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
    {m : ℕ} (c : Cell P I E) (v : Copy m → Fin 4 → P) :=
  ∀ b, ∃ (p : P ≃ P) (u : Copy m ≃ Copy m),
    (∀ i j, p (v i j) = v (u i) (action b j)) ∧
    ∀ n : ℕ, ∃ T : Op (Mode n P) →ₐ[ℝ] Op (Mode n P), Function.Injective T ∧
      (∀ A, T Aᵀ = (T A)ᵀ) ∧ (∀ x j s, T (create order (x,j,s)) = create order (x,p j,s)) ∧
      T (H c n) = H c n ∧
      (∀ x i, T (pair (v i) x) = parity b • pair (v (u i)) x) ∧
      ∀ x, T (avgPair v x) = parity b • avgPair v x

def DWave :=
  Singlet ∧ (∀ (r m q : ℕ) (U d g lam μ : ℝ),
    Character (Square.model r m q U d g lam μ) (Square.corner r)) ∧
    ∀ (r m : ℕ) (U d μ t α g C ν : ℝ),
      Character (Molecule.model r m U d μ t α g C ν) (Molecule.corner r)

variable {I : Type} [Fintype I] [DecidableEq I]

theorem d_character (b : Bool) (v : Fin 4 → Bool → I) :
    D order (fun j => v (action b j)) = parity b • D order v := by
  cases b
  · simp only [action,parity,Bool.false_eq_true,ite_false,one_smul]
    exact D_axis _ _
  simp only [action,parity,ite_true,neg_one_smul]
  exact D_quarter _ _

theorem charge_two (v : Fin 4 → Bool → I) (s t : Fock I) (h : D order v s t ≠ 0) :
    s.card = t.card + 2 := by
  have ht := D_shift order (u:=v) (f:=fun _ => 1) (c:=1) (fun _ _ => rfl) s t h
  simp only [charge,sum_const,nsmul_eq_mul,mul_one] at ht
  exact_mod_cast (sub_eq_iff_eq_add'.mp ht)

theorem spin : Singlet := by
  intro I X _ _ _ v hv
  refine ⟨fun i j => ⟨car_pp order order_injective i j,car_mp order order_injective i j⟩,?_⟩
  intro u b
  exact ⟨D_spin order order_injective hv b u,charge_two _,d_character b (v ∘ u)⟩

def turn (b : Bool) : Fin 4 ≃ Fin 4 :=
  if b then Equiv.addRight 1 else Equiv.subLeft 1

theorem turn_at (b : Bool) (j : Fin 4) : turn b j = action b j := by cases b <;> rfl

end Iris
end Plaquette
