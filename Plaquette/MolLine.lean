module

public import Plaquette.MolPress
public import Plaquette.MolWard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Reduce simultaneous insertions to a power of one ladder and apply the conserved charge. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crown
namespace Twins
open Matrix NormedSpace Tensor Filter Topology Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
variable {t w v u x y r n γ : ℝ}
  {J : Type} [Fintype J] [DecidableEq J] {i j : J}

variable {q : Mix} {κ : Type} [Fintype κ] [DecidableEq κ]
  {μ : Sq κ →ₗ[ℝ] ℝ} {a b c d ε : ℝ}
  {K X Y B U V : Double J} {s z : ℝ} {l p : ℕ}
  {F G : Finset (Tag J)} {k : ℤ}

variable [Nonempty J]
theorem test_line (h : Line J r γ l X k a) (ht : Range t q w r γ)
    (d : Bool) (n : ℕ) (hp : l+n ≤ p) :
    |measure J t q γ (X*key J d^n) - filterCharge (k+n*degree d) (a*r^n)| ≤
      l * dropCost (pop J) p := by
  induction h generalizing d n with
  | start =>
    rw [one_mul,charge,filterCharge,zero_add]
    by_cases hn : (n:ℤ)*degree d=0
    · have hz : n = 0 := by cases d <;> simpa [degree] using hn
      simp [hz]
    simp [hn]
  | @mark l X k a h c A ih =>
    obtain ⟨e,j,b,hj,hb,hc,he,hd⟩ := ht.trim h.norm c A d n
    have hh := align hc he hb (ih e j (by omega))
    have hm := move_power (legal J t q γ) h.norm (A.simple J c) d n
    refine (abs_sub_le _ _ _).trans ((add_le_add hm
      ((abs_sub_le _ _ _).trans (add_le_add hd hh))).trans ?_)
    have hz := pop_pos J
    have hr := mul_le_mul_of_nonneg_right
      (show (n:ℝ) ≤ p by exact_mod_cast (show n ≤ p by omega)) (by positivity : 0 ≤ 2 / pop J)
    unfold dropCost
    push_cast
    linarith only [hr]

theorem value_line (h : Line J r γ l X k a) (ht : Range t q w r γ) (hp : l ≤ p) :
    |measure J t q γ X - filterCharge k a| ≤ l * dropCost (pop J) p := by
  simpa using test_line h ht false 0 hp

end Twins
end Crown
end Plaquette
