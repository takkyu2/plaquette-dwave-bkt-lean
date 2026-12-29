module

public import Plaquette.BasicGrant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The linear gain and full quadratic bound of the homogeneous evolution. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d a : ℕ} {X Y Z₀ : Label n} {s h M N W b : ℝ}
    {P Q : Packet n} {o : Site n}
variable {α : Type} {G H J : Contact α} {A B C D E U V : Finset α} {x y : α}
    {X₀ Y₀ : α → Label n} {p u : α → Packet n} {w : α → ℂ} {m v : α → ℝ}

variable {F K L : Batch n} {q w₀ : Label n → ℝ} {r t₀ p₀ : ℝ} {t : ℂ}


def capacity (M : ℝ) (t : ℂ) := 2*(M+multiplierCost*‖t‖)

def remainder (j k : ℕ) (F : Batch n) (t : ℂ) :=
  let p := basic j k F t
  restrictTo j (p.left j k) + p.tail j k

def divisor (j k : ℕ) (F : Batch n) (t : ℂ) := (basic j k F t).amount j k

theorem basic_next (j k : ℕ) (F : Batch n) (t : ℂ) :
    (basic j k F t).next j k =
      remainder j k F t + singleSite ((basic j k F t).direction j) := by
  simp only [Plan.next,remainder,add_right_comm]

variable {ρ : ℝ} (c : Setup n s h j k b r ρ)

variable (hz : Sized s h j r F M) (he : EvenAt j F) (hd : t = 0 ∨ dial j ≤ 1)
    (hs : enough b r 1 (capacity M t))

include c hz he hd hs

theorem Setup.exact :
    divisor j k F t ≠ 0 ∧
    roll j k (assembly j (family j F t)) =
      divisor j k F t • assembly k ((basic j k F t).next j k) := by
  obtain ⟨q,g⟩ := hz
  have v := c.grant g he hd
  have l := (c.input g hd).double
  exact ⟨v.nonzero c.wide c.heavy l hs,v.update c.wide c.heavy l hs⟩

theorem Setup.remainder :
    Sized s h k r (Coarse.remainder j k F t)
      (grow b*ρ*M + quadRate r b * capacity M t ^ 2) := by
  refine (c.linear hz he t).add ?_
  obtain ⟨q,g⟩ := hz
  exact (c.grant g he hd).tail c.wide c.heavy (c.input g hd).double hs

end Coarse
end Plaquette
