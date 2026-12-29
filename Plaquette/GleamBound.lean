module

public import Plaquette.GleamSpread
public import Plaquette.Planes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-! Volume normalization and a sufficient kinetic estimate per cell. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Gleam
open Matrix Tensor Mirror NormedSpace Filter Topology
open scoped Matrix.Norms.Operator
set_option synthInstance.maxSize 4096
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {g β a t C : ℝ} {K J : Sq ι}

open Crystal
open Crystal.Flow (length length_pos)
variable {n d : ℕ} {i j : Fin n} {b : Cycle d}

variable {v : ι → ℝ} {A : Grid n d → Sq ι}

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
theorem base_symmetric (h : (total K J).IsSymm) : K.IsSymm := by
  have he := h.eq
  rw [total,transpose_add,transpose_add,transpose_transpose,add_comm Jᵀ] at he
  exact add_right_cancel he

theorem scale_exact (hn : 2 ≤ n) (d : ℕ) (g : ℝ) :
    (4*10^9*g^2*volume n d) * speed d^2 = 10^9*g^2*length d^(n-2) := by
  rw [Layer.volume_count,show length d ^ n = length d ^ (n-2) * length d ^ 2 by
    rw [← pow_add,Nat.sub_add_cancel hn],speed]
  have hl := length_pos d
  field_simp
  ring

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
theorem kinetic (A : Grid n d → Sq ι) (μ : Sq ι →ₗ[ℝ] ℝ)
    (h : ∀ x, μ (A x + (A x)ᵀ) ≤ 4*10^9*g^2) :
    μ ((∑ x, A x) + (∑ x, A x)ᵀ) ≤ 4*10^9*g^2*volume n d := by
  rw [transpose_sum,← sum_add_distrib,map_sum]
  simpa only [sum_const,card_univ,nsmul_eq_mul,volume,mul_comm (Fintype.card _ : ℝ)] using
    sum_le_sum (s:=univ) (fun x _ => h x)

theorem response_bound (hn : 2 ≤ n) (hb : 0 < β)
    (h : Shift v K 0) (ha : ∀ x, Shift v (A x) (ramp i b (Crystal.step i x)-ramp i b x))
    (hh : (total K (∑ x, A x)).IsSymm)
    (hm : ∀ x, Gibbs.avg (β • total K (∑ y, A y)) (A x + (A x)ᵀ) ≤ 4*10^9*g^2) :
    Mirror.response β (sumZ K A i b β) ≤ 10^9*g^2*length d^(n-2) := by
  rw [spread h ha,← scale_exact hn]
  have hv := volume_pos n d
  exact ceiling (base_symmetric hh) hb (by positivity) (kinetic A _ hm) _

end Gleam
end Plaquette
