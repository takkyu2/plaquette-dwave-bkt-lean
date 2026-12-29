module

public import Plaquette.JadeCos
public import Plaquette.JadeNet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Simultaneous upper and three-point lower bounds on all projected sums. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Angular
open Filter Topology Harmonic Polymer Seed.Coat Coarse.Choices Veil
open scoped Classical ComplexConjugate
variable {n N M : ℕ} {a t : ℝ} {F H : Errors n} {A B S : Part n} {x y z : Site n}
  {j k : Current n} {e : Bond n} {θ : Bond n → ℝ}

theorem finite_sums (h : ∀ θ, ∃ t : ℝ, 0 < t ∧ polynomial F θ N univ = ↑t)
    (x y z : Site n) :
    portion F N x y ≤ portion F N x x ∧
    2*portion F N x z + 2*portion F N y z - 3*portion F N x x ≤ portion F N x y := by
  obtain ⟨L,hL,hE⟩ := project F N
  constructor
  · have ht := hL (display F N x x - display F N x y) (fun f => by
      obtain ⟨t,hp,ht⟩ := h (color f)
      rw [Pi.sub_apply,Complex.sub_re,display_re ht,display_re ht,sub_self,mul_zero,
        Real.cos_zero,sub_nonneg]
      exact mul_le_mul_of_nonneg_right (Real.cos_le_one _) hp.le)
    simpa only [map_sub,hE,Complex.sub_re,Complex.ofReal_re,sub_nonneg] using ht
  have ht := hL _ (real_test h x y z)
  simp only [map_add,map_sub,map_smul,hE,smul_eq_mul,← Complex.ofReal_ofNat,
    ← Complex.ofReal_mul,← Complex.ofReal_sub,← Complex.ofReal_add,Complex.ofReal_re] at ht
  linarith

theorem reach (n : ℕ) :
    Tendsto (fun N : ℕ => box (univ : Part n) (2*N)) atTop atTop := by
  refine tendsto_atTop.mpr fun S => ?_
  let p (j : Current n) := univ.sup (fun e => (j e).natAbs)
  filter_upwards [eventually_ge_atTop (S.sup p)] with N hN j hj
  refine mem_box.mpr ⟨fun _ he => False.elim (he (mem_univ _)),fun e => ?_⟩
  have hn := (le_sup (f:=fun e => (j e).natAbs) (mem_univ e)).trans
    ((le_sup (f:=p) hj).trans hN)
  rw [← Int.natCast_natAbs]
  omega

end Angular
end Plaquette
