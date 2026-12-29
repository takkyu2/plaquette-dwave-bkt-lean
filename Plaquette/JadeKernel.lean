module

public import Plaquette.JadeBase
public import Plaquette.EVisible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Finite Fourier polynomials with a strictly positive lower bound uniform in the edge angle. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Angular
open Filter Topology Harmonic Polymer Seed.Coat Coarse.Choices Veil
open scoped Classical ComplexConjugate
variable {n N M : ℕ} {a t : ℝ} {F H : Errors n} {A B S : Part n} {x y z : Site n}
  {j k : Current n} {e : Bond n} {θ : Bond n → ℝ}

def kernel (a : ℝ) (N : ℕ) (t : ℝ) :=
  ∑ k ∈ Theta.band (2*N), ray t k * (pairBase a k:ℂ)

theorem expand (a : ℝ) (N : ℕ) (t : ℝ) :
    kernel a N t = ∑ k ∈ Theta.band N, harmonic a t k := by
  rw [kernel,← sum_filter_of_ne (p:=Even) (fun k _ h =>
    Classical.byContradiction fun hn => h (by simp [pairBase,hn]))]
  symm
  refine sum_bij' (fun k _ => k+k) (fun i _ => i/2) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    exact mem_filter.mpr ⟨Theta.mem_band.mpr (by
      have := abs_le.mp (Theta.mem_band.mp hk);rw [abs_le];omega),k,rfl⟩
  · intro i hi
    rw [Theta.mem_band,abs_le]
    have := abs_le.mp (Theta.mem_band.mp (mem_filter.mp hi).1)
    omega
  · intro k _
    omega
  · intro i hi
    obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
    omega
  intro k _
  rw [harmonic,base_even]

theorem fill_band : Tendsto Theta.band atTop atTop := by
  apply tendsto_atTop.mpr
  intro S
  filter_upwards [eventually_ge_atTop (S.sup Int.natAbs)] with N hN
  intro k hk
  rw [Theta.mem_band,← Int.natCast_natAbs]
  exact_mod_cast (le_sup (f:=Int.natAbs) hk).trans hN

theorem absolute (ha : Big a) : Summable (base a) :=
  Summable.of_norm_bounded (sum_shell (prices ha).1).summable fun k => by
    rw [Real.norm_eq_abs];exact base_bound ha _

theorem remainder (ha : Big a) (t : ℝ) (N : ℕ) :
    ‖(∑' k, harmonic a t k)-kernel a N t‖ ≤
      (∑' k, base a k) - ∑ k ∈ Theta.band N, base a k := by
  rw [expand,← (harmonic_sum ha t).sum_add_tsum_compl (s:=Theta.band N),
    ← (absolute ha).sum_add_tsum_compl (s:=Theta.band N),add_sub_cancel_left,add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm ((harmonic_sum ha t).norm.subtype _)).trans_eq ?_
  apply tsum_congr
  intro k
  rw [harmonic,norm_mul,ray_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (show 0 < base a k.val from Real.exp_pos _)]

theorem bright (ha : Big a) :
    ∀ᶠ N in atTop, ∀ t, (rent a)⁻¹ ≤ (kernel a N t).re := by
  have hp := (absolute ha).hasSum.comp fill_band
  have hh := hp.const_sub (∑' k, base a k)
  rw [sub_self] at hh
  filter_upwards [hh.eventually (ge_mem_nhds (inv_pos.mpr (rent_pos a)))] with N hN t
  have ht := (Complex.re_le_norm _).trans ((remainder ha t N).trans hN)
  rw [Complex.sub_re,dual_form ha,Complex.ofReal_re] at ht
  linarith only [ht,bottom ha (t/Real.pi)]

end Angular
end Plaquette
