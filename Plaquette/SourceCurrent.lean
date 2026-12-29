module

public import Plaquette.Kirchhoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exact traces on the two divergence classes in any valid canonical sector or the full Fock space. -/
@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Plaquette
namespace Harmonic


open Matrix NormedSpace
open scoped Matrix.Norms.Operator
variable {n : ℕ} {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  (c : Cell P I E) (k : Option ℕ) (β : ℝ)

def closed (j : Current n) : Prop := ∀ f, outflow j f = 0

def openPair (x y : Site n) (j : Current n) : Prop := ∀ f, outflow j f = 2 * (f x - f y)

def loops (j : Current n) := coeff c k β (1 : RealOp P n k) j

def pairWeight (p r : Fin 4 → P) (x y : Site n) (j : Current n) :=
  coeff c k β (block k (observable p r x y)) j

theorem source_free (hk : valid (Mode n P) k) {j : Current n}
    (hj : loops c k β j ≠ 0) : closed j := by
  intro f
  refine conservation c k β hk _ j hj f ?_
  intro i l h
  obtain rfl : i = l := by by_contra he; simp [he] at h
  exact sub_self _

theorem source_pair (hk : valid (Mode n P) k) (p r : Fin 4 → P) (x y : Site n)
    {j : Current n} (hj : pairWeight c k β p r x y j ≠ 0) : openPair x y j := by
  intro f
  rw [mul_sub,sub_eq_add_neg]
  exact conservation c k β hk _ j hj f
    (((pair_shift f p x).mul (pair_shift f r y).transpose).block k)

theorem total (hk : valid (Mode n P) k) (B : RealOp P n k) :
    HasSum (coeff c k β B) (exp ((-β) • block k (H c n)) * B).trace := by
  apply Complex.hasSum_ofReal.mp
  simpa only [phase_zero,Complex.exp_zero,one_mul,linkTrace_zero,physical_gen]
    using electronic c k β hk B 0

theorem uncharged (hk : valid (Mode n P) k) :
    HasSum (fun j : {j : Current n // closed j} => loops c k β j.val) (Z k (H c n) β) := by
  have ho : Function.support (loops (n:=n) c k β) ⊆ {j | closed j} :=
    fun _ h => source_free c k β hk h
  apply (hasSum_subtype_iff_of_support_subset ho).mpr
  have h := total c k β hk (1 : RealOp P n k)
  rw [mul_one] at h
  exact h

theorem two_charges (hk : valid (Mode n P) k) (p r : Fin 4 → P) (x y : Site n) :
    HasSum (fun j : {j // openPair x y j} => pairWeight c k β p r x y j / Z k (H c n) β)
      (corr c k β p r x y) := by
  have ho : Function.support (pairWeight c k β p r x y) ⊆ {j | openPair x y j} :=
    fun _ h => source_pair c k β hk p r x y h
  exact ((hasSum_subtype_iff_of_support_subset ho).mpr
    (total c k β hk (block k (observable p r x y)))).div_const _

end Harmonic
end Plaquette
