module

public import Plaquette.BankTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Canonical disintegration of the trace and each current coefficient, including all insertions. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Bank
open Matrix NormedSpace Harmonic Filter Topology Tensor
open scoped Matrix.Norms.Operator
variable {ι : Type} [DecidableEq ι] [Fintype ι]
  {n j k : ℕ} {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]

variable (c : Cell P I E) (β : ℝ) (z : LinkField n)

variable (X : Op (Mode n P)) (f : ℕ → ℝ)

def marked (X : Op ι) (f : ℕ → ℝ) : Sq (Full ι) := diagonal (fun i => f (count i)) * block none X

theorem weighted :
    twin c none β (marked X f) z = ∑ k ∈ counts (Mode n P),
      (f k:ℂ)*twin c (some k) β (block (some k) X) z := by
  have h := conserved c β z
  have he : liftR (diagonal (fun i : Full (Mode n P) => f (count i))) =
      diagonal (fun i => (f (count i):ℂ)) := by
    ext i j; by_cases hi : i=j <;> simp [hi]
  rw [twin,linkTrace,marked,liftR_mul,he,← matrix,decompose_mul (fun j => (f j:ℂ)) _ _ h.heat]
  refine sum_congr rfl fun k _ => ?_
  rw [h.heat_at,at_sector]
  rfl

theorem combined {S : Type} [Fintype S] {F : (S → ℂ) → ℂ}
    {p : Freq S → ℝ} {G : ℕ → (S → ℂ) → ℂ} {u : ℕ → Freq S → ℝ} {D : Finset ℕ}
    (hp : Laurent F (fun j => (p j:ℂ)))
    (hu : ∀ k ∈ D, Laurent (G k) (fun j => (u k j:ℂ)))
    (he : ∀ z, F z = ∑ k ∈ D, (f k:ℂ)*G k z) (j : Freq S) :
    p j = ∑ k ∈ D, f k*u k j := by
  have hh : Laurent F (fun j => (↑(∑ k ∈ D, f k*u k j):ℂ)) := by
    intro v
    rw [he]
    refine (hasSum_sum (s:=D) (fun k hk => (hu k hk v).mul_left (f k:ℂ))).congr_fun fun m => ?_
    dsimp only
    rw [Complex.ofReal_sum,mul_sum]
    exact sum_congr rfl fun k _ => by rw [Complex.ofReal_mul,mul_left_comm]
  exact Complex.ofReal_inj.mp (congrFun (hp.unique hh) j)

theorem by_count (u : Current n) :
    coeff c none β (marked X f) u =
      ∑ k ∈ counts (Mode n P), f k * coeff c (some k) β (block (some k) X) u :=
  combined f (electronic c _ β (full_ok _) _)
    (fun _ hk => electronic c _ β (charge_ok hk) _) (fun z => weighted c β z X f) u

end Bank
end Plaquette
