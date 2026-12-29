module

public import Plaquette.SillControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Phase-independent bounds on the increments of directed coupling amplitudes. -/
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

def Pure (θ : LinkField n) := ∀ e, conj (θ e) = -θ e

theorem Pure.norm (h : Pure θ) (e : Bond n) : ‖Complex.exp (θ e)‖ = 1 := by
  rw [Complex.norm_exp]
  have he := congrArg Complex.re (h e)
  rw [Complex.conj_re,Complex.neg_re] at he
  rw [show (θ e).re = 0 by linarith,Real.exp_zero]

theorem Pure.neg (h : Pure θ) : Pure (-θ) := by
  intro e
  rw [Pi.neg_apply,map_neg,h e]

structure Disc (x : Site n) (s : Finset (Bond n)) (w a : LinkField n) : Prop where
  small : ∀ j ∈ s, ‖w j‖ ≤ 4096
  rest : ∀ j ∉ s, w j = mask (outside x s) j
  near : ∀ e, ‖a e‖ ≤ eps n

theorem Disc.neg (h : Disc x s w a) : Disc x s w (-a) :=
  ⟨h.small,h.rest,fun i => by rw [Pi.neg_apply,norm_neg]; exact h.near i⟩

theorem Disc.step (h : Disc x s w a) (hp : Pure θ) (e : Bond n) :
    ‖w e * Complex.exp ((θ+a) e) - Complex.exp (θ e)‖ ≤ loss x s e := by
  rw [Pi.add_apply,Complex.exp_add,mul_left_comm,← mul_sub_one,norm_mul,hp.norm,one_mul]
  exact amp h.small h.rest _ _ (h.near e)

theorem Disc.size (h : Disc x s w a) (hp : Pure θ) (e : Bond n) :
    ‖w e * Complex.exp ((θ+a) e) - 1‖ ≤ 17000 := by
  have he := h.step hp e
  have hh : loss x s e ≤ 16386 := by unfold loss;split <;>linarith [eps_le n]
  have hv := norm_sub_norm_le (w e * Complex.exp ((θ+a) e)) (Complex.exp (θ e))
  rw [hp.norm] at hv
  refine (norm_sub_le ..).trans ?_
  rw [norm_one];linarith

end Wake
end Plaquette
