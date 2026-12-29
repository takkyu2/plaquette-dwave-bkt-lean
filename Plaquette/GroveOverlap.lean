module

public import Plaquette.GroveWeights
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The exact reflected overlap with complex sources on all time windows. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror Filter Topology
open scoped Kronecker Matrix.Norms.Operator
namespace Grove
set_option synthInstance.maxSize 4096

variable {I J κ C α : Type} [DecidableEq I] [DecidableEq J]
    [Fintype κ] [DecidableEq κ] [Fintype C] [DecidableEq C]

variable [Fintype I] [Fintype J] {τ : Type} [Fintype τ] [DecidableEq τ]

variable {H : α → Sq τ} {F : J → Duo τ α} {a : Slice C κ α} {P : Sq κ}
    {D : I → Duo κ α} {p : Bool → I → J}

theorem source_pair (a : Slice C κ α) (l : List α) (D : I → Duo κ α)
    (u v : I → ℂ) (n : ℕ) :
    source a l D u n ⬝ᵥ star (source a l D v n) =
      ∑ s, ∑ t, (mon u s * star (mon v t)) * ((slab a l D s n ⬝ᵥ slab a l D t n : ℝ):ℂ) := by
  rw [source,source,star_sum,sum_dotProduct]
  simp only [dotProduct_sum]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  simp only [dotProduct,Pi.smul_apply,smul_eq_mul,Pi.star_apply,Complex.star_def,map_mul,
    Complex.conj_ofReal,Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem Frame.overlap [Nonempty κ] [Nonempty τ] (hf : Frame H F a P D p)
    (l : List α) {w : J → ℂ} {u v : I → ℂ} (hw : FitsAt p w u v) :
    Tendsto (fun n => source a l D u n ⬝ᵥ star (source a l D v n)) atTop
      (𝓝 (series H l F w)) := by
  simp only [source_pair,series]
  rw [gather_sum hf.split]
  refine tendsto_finsetSum _ fun s _ => tendsto_finsetSum _ fun t _ => ?_
  rw [hw.collect hf.split,moment,packet_map]
  have hh := (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (hf.limit l s t)).const_mul (mon u s * star (mon v t) * (-1:ℂ)^s.card)
  simp only [Function.comp_def,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_neg,
    Complex.ofReal_one] at hh
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  rw [mul_assoc (mon u s * star (mon v t)),← mul_assoc ((-1:ℂ)^s.card),← mul_pow]
  simp

end Grove
end Surface
end Plaquette
