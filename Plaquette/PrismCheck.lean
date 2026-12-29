module

public import Plaquette.PrismRay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The unshifted source is obtained from the two verified local trial vectors.
Only the two approximate solutions of the shifted systems are supplied as data. -/
@[expose] public section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix
namespace Prism

abbrev Packet := Mark → Word → ℕ

def active (m : Mark) (s : Word) : Bool :=
  count s false == electrons m false && count s true == 3

theorem active_iff (m : Mark) (s : Word) :
    active m s = true ↔ ∀ t, nSpin t (occ s) = (electrons m t:ℝ) := by
  rw [Bool.forall_bool]
  simp only [active,Bool.and_eq_true,beq_iff_eq,← count_eq,Nat.cast_inj]
  rfl

noncomputable def start (m : Mark) (s : Word) : ℤ :=
  Forge.act (component Trial.sample (src m)) ((ray m).row s)

variable (p : Packet)
def raw (m : Mark) (b : Bool) (s : Word) : ℤ :=
  if active m s then
    (↑((p m s >>> (if b then 64 else 0)) % 18446744073709551616) : ℤ) - 9223372036854775808
  else 0

noncomputable def residual (m : Mark) (b : Bool) (s : Word) : ℤ :=
  10^10 * Forge.act (raw p m b) (center.row s) +
    (if b then 132986614361146 else 125078614361146) * raw p m b s -
    10^13 * start m s + if b then 384000000000 * raw p m false s else 0

noncomputable def spot (m : Mark) (s : Word) : Bool :=
  (!active m s) || (decide ((residual p m false s).natAbs ≤ 10^17) &&
    decide ((residual p m true s).natAbs ≤ 10^17) &&
    decide ((raw p m false s).natAbs ≤ 10^18) &&
    decide ((raw p m true s).natAbs ≤ 10^18))

noncomputable def window (i : ℕ) : Bool :=
  let s := word i
  spot p (false,0) s && spot p (true,0) s &&
  spot p (false,1) s && spot p (true,1) s &&
  spot p (false,2) s && spot p (true,2) s

theorem passed (u : Covers (window p) 0 16384) (m : Mark) (s : Word) : spot p m s = true := by
  have k := u s.val (Nat.zero_le _) s.isLt
  simp only [window,word,Nat.mod_eq_of_lt s.isLt,Bool.and_eq_true] at k
  rcases k with ⟨⟨⟨⟨⟨p₁,p₂⟩,p₃⟩,p₄⟩,p₅⟩,p₆⟩
  rcases m with ⟨a,i⟩
  cases a <;> fin_cases i
  · exact p₁
  · exact p₃
  · exact p₅
  · exact p₂
  · exact p₄
  · exact p₆

noncomputable def exit1 (m : Mark) (s : Word) : ℤ :=
  10000 * start m s - 384 * raw p m false s

noncomputable def exit2 (m : Mark) (s : Word) : ℤ :=
  exit1 p m s - 16200 * raw p m true s

noncomputable def product (m l : Mark) (i : Fin 5) (s : Word) : ℤ :=
  if !active m s then 0 else
  if i = 0 then 10000 * start m s * raw p l false s
  else if i = 1 then exit1 p m s * raw p l false s
  else if i = 2 then exit1 p m s * raw p l true s
  else if i = 3 then exit2 p m s * raw p l true s
  else exit2 p m s * exit2 p l s

end Prism

end Seven
end Plaquette
