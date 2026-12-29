module

public import Plaquette.TideSum
public import Plaquette.TideProj
public import Plaquette.TideEdge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Two extensive bounds on the zero-divergence sum, before taking the current cutoff away. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Angular
open Filter Topology Harmonic Polymer Seed.Coat Coarse.Choices Veil
open scoped Classical ComplexConjugate
variable {n N M : ℕ} {a t : ℝ} {F H : Errors n} {A B S : Part n} {x y z : Site n}
  {j k : Current n} {e : Bond n} {θ : Bond n → ℝ}

variable {b : ℝ} {f : Part n → ℝ}

def cost (b : ℝ) (n : ℕ) := (1+tariff b)*Fintype.card (Bond n)

theorem tide (ha : Big a) (h : a ≤ b)
    (hF : Inputs F) (hb : Seed.Coat.budget a (Cable.coat a F)) (hr : EvenAt F) (x : Site n) :
    ∀ᶠ N in atTop, Real.exp (-cost b n) ≤ portion F N x x ∧
      portion F N x x ≤ Real.exp (cost b n) := by
  filter_upwards [bright ha] with N hn
  refine Angular.squeeze (fun θ => ?_) x
  let f := reduced (Cable.coat a F) θ a N
  let g := fun e : Bond n => (kernel a N (θ e)).re
  have he : polynomial F θ N univ = ↑(total f univ * ∏ e, g e) := by
    rw [extract a,Polymer.total,sum_mul,Complex.ofReal_sum]
    exact sum_congr rfl fun _ _ => normalize (even_coat hr _) hn θ _
  have hp : Gentle n f := gentle ha (Cable.coat_input _ hF) hb (even_coat hr a) hn θ
  have hL : Real.exp (-tariff b) ^ Fintype.card (Bond n) ≤ ∏ e, g e := by
    rw [← card_univ,← prod_const]
    exact prod_cost (fun _ _ => (Real.exp_pos _).le) (fun e _ => (edge_price ha h hn (θ e)).1)
  have hU : (∏ e, g e) ≤ Real.exp (tariff b) ^ Fintype.card (Bond n) := by
    rw [← card_univ,← prod_const]
    exact prod_cost (fun e _ => (Real.exp_pos _).le.trans (edge_price ha h hn (θ e)).1)
      (fun e _ => (edge_price ha h hn (θ e)).2)
  rw [he,Complex.ofReal_re]
  obtain ⟨hl,hu⟩ := hp.tide univ
  constructor
  · refine le_trans ?_ (mul_le_mul hl hL (by positivity) hp.positive.le)
    rw [← Real.exp_nat_mul,← Real.exp_add,cost,card_univ]
    exact le_of_eq (congrArg Real.exp (by ring))
  refine (mul_le_mul hu hU (le_trans (by positivity) hL) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,cost,card_univ]
  ring_nf

end Angular
end Plaquette
