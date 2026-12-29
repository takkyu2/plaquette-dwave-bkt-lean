module

public import Plaquette.WakeTherm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The difference of two realified bond contributions is controlled by the difference of their two coefficients. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

open Matrix Tensor NormedSpace Net Filter Topology
open scoped Matrix.Norms.Operator ComplexConjugate
namespace Wake
variable {J : Type} [Fintype J] [DecidableEq J] {n : ℕ}
    {A : Sq J} {T : Bond n → Sq J} {θ w a : LinkField n}
    {x : Site n} {s : Finset (Bond n)}

open Square

omit [Fintype J] [DecidableEq J] in
theorem ways (A : Sq J) (x y z w : ℂ) :
    twoWay A (x-1) (y-1) - twoWay A (z-1) (w-1) = twoWay A (x-z) (y-w) := by
  ext ⟨i,b⟩ ⟨j,c⟩
  cases b <;> cases c <;> simp [twoWay,symmPart,dbl,Function.swap] <;> ring

set_option synthInstance.maxSize 4096
variable {r m q : ℕ} {U d g lam μ : ℝ}
    {c : Cell (Orb r m) (Inside r m q) (Channel m q)}

theorem Disc.difference (h : Disc x s w a) (hp : Pure θ) (e : Bond n)
    (hc : c = model r m q U d g lam μ) :
    Across (doubled n r m) e
      (changeEdge c w (θ+a) e - changeEdge c 1 θ e) (loss x s e / 32768 * available m q g lam) := by
  subst c
  have hh := h.neg.step hp.neg e
  rw [← neg_add,Pi.neg_apply,Pi.neg_apply] at hh
  rw [changeEdge,changeEdge,ways,Pi.one_apply,one_mul,one_mul]
  exact twoWay_bound _ _ _ _ _ _ _ _ _ (h.step hp e) hh

theorem Disc.entire (h : Disc x s w a) (hp : Pure θ) (e : Bond n)
    (hc : c = model r m q U d g lam μ) :
    Across (doubled n r m) e (changeEdge c w (θ+a) e) (1 * available m q g lam) := by
  subst c
  have hh := h.neg.size hp.neg e
  rw [← neg_add,Pi.neg_apply] at hh
  rw [changeEdge,show (1:ℝ)*available m q g lam = (32768/32768)*available m q g lam by norm_num]
  exact twoWay_bound _ _ _ _ _ _ _ _ _ ((h.size hp e).trans (by norm_num)) (hh.trans (by norm_num))

theorem Disc.actual (h : Disc x s w a) (hp : Pure θ) (e : Bond n) :
    ‖Alcove.actual w (θ+a) e‖ ≤ 32768 := by
  have hh := h.neg.size hp.neg e
  rw [← neg_add,Pi.neg_apply] at hh
  have he (z : ℂ) (hz : ‖z-1‖ ≤ 17000) : ‖z‖ ≤ 17001 := by
    have ht := norm_sub_norm_le z 1
    rw [norm_one] at ht
    linarith
  rw [Alcove.actual,Alcove.mixed,norm_div]
  have hw := norm_add_le (w e * Complex.exp ((θ+a) e))
    (star (w e * Complex.exp (-(θ+a) e)))
  rw [norm_star,Complex.star_def] at hw
  rw [show ‖(2:ℂ)‖ = 2 by norm_num,Complex.star_def]
  linarith only [hw,he _ hh,he _ (h.size hp e)]

end Wake
end Plaquette
