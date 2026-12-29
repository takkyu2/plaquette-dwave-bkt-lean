module

public import Plaquette.PHeat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Affine test covariance on small patches never uses the ambiguous value at an antipode. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
    {F : Batch n} {i l : Bool} {t : ℝ}


namespace Picture
variable (e : Picture n)

theorem support (h : SmallAt j X o) (ha : 1000*spanR j < side n)
    {f : Face n} (hf : Lives X (margin j+2) f) (hx : f x ≠ 0) :
    2*R (x-o) < side n := by
  obtain ⟨y,hy,hl⟩ := hf _ hx
  have := chain_dist x y o
  have := h.localFit y hy
  unfold margin at hl
  have := span_pos j
  omega

theorem test_affine (h : SmallAt j X o) (ha : 1000*spanR j < side n)
    {f g : Face n} (hf : Lives X (margin j+2) f) (hg : Lives X (margin j+2) g)
    (m : ℤ) (i : Bool) :
    Test.moment (e.site o) (e.dir i) (e.stamp (tag m f g)) =
      (sign e.flip*sign (e.rev i)) * e.value (Test.moment o i (tag m f g)) := by
  unfold Test.moment pairWith
  rw [← Equiv.sum_comp e.site,map_sum,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [stamp_at,map_mul,e.real]
  by_cases hv : 2*R (x-o)<side n
  · rw [e.chart i hv]
    cases e.rev i <;> simp [sign,signed]
  have hz : f x = 0 := by by_contra hp; exact hv (support h ha hf hp)
  have hw : g x = 0 := by by_contra hp; exact hv (support h ha hg hp)
  simp [tag,pack,hz,hw]

theorem test_pair (h : SmallAt j X o) (ha : 1000*spanR j < side n)
    {f g : Face n} (hf : Lives X (margin j+2) f) (hg : Lives X (margin j+2) g)
    (m : ℤ) (i l : Bool) :
    second (e.site o) (e.dir i) (e.dir l) (e.stamp (tag m f g)) =
      (sign (e.rev i)*sign (e.rev l)) * e.value (second o i l (tag m f g)) := by
  have hm : (e.stamp (tag m f g)).1 = 0 ↔ (tag m f g).1 = 0 := by
    cases hc : e.mark <;> simp [stamp,signed,hc]
  unfold second neutralOnly
  simp only [hm,apply_ite e.value,map_zero,mul_ite,mul_zero]
  split
  · rw [e.test_affine h ha hf hg,e.test_affine h ha hf hg,map_mul]
    cases e.flip <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] <;> ring
  rfl

theorem coefficient (h : SmallAt j X o) (ha : 1000*spanR j < side n)
    (hp : On X (margin j+2) P) (i l : Bool) :
    amplitude (e.send P) (e.site o) (e.dir i) (e.dir l) =
      (sign (e.rev i)*sign (e.rev l)) * e.value (amplitude P o i l) := by
  unfold amplitude
  induction hp with
  | single m hf hg => rw [send_atom,act_mon,act_mon,e.test_pair h ha hf hg]
  | add _ _ hu hv => rw [map_add,act_add,act_add,map_add,hu,hv,mul_add]
  | scale _ c hu => rw [send_smul,act_smul,act_smul,map_mul,hu,mul_left_comm]

end Picture

end Coarse
end Plaquette
