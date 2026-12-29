module

public import Plaquette.VaporPacked
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Lift the finite odd-current projection without increasing the absolute budget. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Fog
open Harmonic Beads Veil Filter Topology Seed.Coat Coarse.Choices
variable {n N m : ℕ} {a b x ε δ K r R M : ℝ} {j k : ℤ}
  {F H : Errors n} {A B D : Seed.Coat.Part n} {u v : Current n}
  {I : Type} [Fintype I] [DecidableEq I]
open Cable

open scoped Classical

def packZ (P : Seed.Coat.Part n → Current n → ℂ) (A : Seed.Coat.Part n) (u : Current n) :=
  ∑ j ∈ box A 1, (share A j:ℂ) * P A (combine u j)

theorem odd_line (ha : Big a) {p : ℝ → Errors n} {P : ℂ → Seed.Coat.Part n → Current n → ℂ}
    (hp : Mist.Line r a p P) :
    Mist.Line r a (fun t => packet (p t)) (fun z => packZ (P z)) := by
  refine ⟨hp.pos,fun A b => DifferentiableOn.fun_sum fun _ _ =>
    (differentiableOn_const _).mul (hp.smooth _ _),fun t ht A b => ?_,fun z hz => ?_,
    fun _ ht => packet_input (hp.data _ ht)⟩
  · simp only [packZ,hp.line _ ht,packet,Complex.ofReal_sum,Complex.ofReal_mul]
  have hh := packet_budget (hp.cost _ hz) ha
  refine fun A N => le_trans (sum_le_sum fun u _ => ?_) (hh A N)
  refine mul_le_mul_of_nonneg_right ?_ (bill_pos ..).le
  rw [abs_norm]
  refine (norm_sum_le ..).trans ?_
  rw [packet]
  refine le_trans (sum_le_sum fun j _ => ?_) (le_abs_self _)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (share_nn ..)]

open Test Coarse Coarse.Background

theorem transfer {p q : ℝ → Errors n}
    {P Q : ℂ → Seed.Coat.Part n → Current n → ℂ} {w : Winding} {x y : Site n}
    {d : ℕ} {w₀ : Winding} (ha : Stretch a (lengthR d))
    (hb : Calibrated n d m w₀ (Coarse.Choices.tiny a) (other a) ε)
    (he : ε ≤ 1/100) (hf : Mist.Line r a p P) (hg : Mist.Line r a q Q)
    (hs : ∀ t, |t| < r → Symm (p t))
    (hc : ∀ t, |t| < r → Common x y (p t) (q t))
    (hw : shortBand n (levels d m) w)
    (hxy : x=y ∨ 13440000 ≤ Plaquette.R (x-y)) :
    Air.Pair (Coarse.Sky.window n a r) (Mist.limitCost n) 2
      (fun v => (exactSum a (packet (p v)) 0 0 0:ℂ))
      (fun v => (exactSum a (packet (q v)) x y w:ℂ)) :=
  Mist.exact_compare ha hb he (odd_line ha.big hf) (odd_line ha.big hg)
    (fun t ht => packet_symm (hs t ht)) (fun t ht => packet_common (hc t ht)) hw hxy

end Fog
end Plaquette
