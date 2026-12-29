module

public import Plaquette.RimeGain
public import Plaquette.SquareBound
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The sharper price of a square probe on a single time interval. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Surface
open Matrix Tensor Mirror Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace SquareBlock
open Crystal Local Plaquette.Lattice
set_option synthInstance.maxSize 4096
variable {n d M m R N : ℕ} {g β : ℝ} {X ι : Type} [Fintype X] [DecidableEq X]
    [Fintype ι] [DecidableEq ι]

open Crystal.Canopy Crystal.Layer
theorem dense_price (hm : 0 < m) (hg : 0 < g) :
    Canopy.price (Rose.tint (probe 64 m)) (2/(80*g)) * (18*m*g^2) ≤ 1/3000 := by
  simp only [Canopy.price,Rose.tint,Rose.dye_norm,probe_abs hm,sum_const,card_univ,
    Label,Canopy.Part,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul,gain]
  have hs := Lattice.strength_pos
  push_cast
  field_simp
  nlinarith only [Lattice.strength_floor]

variable (hd : 0 < d) (hn : 64 + 2*2 ≤ 70) (he : Even d)
    (hg : 0 < g) (ht : 80*m ≤ β)

theorem mono_charge (a : Fin 2) (b : Cycle d) :
    Rose.Charge (cut hd hn he hg ht a b) (fun _ : Unit => Tide.attenuate (probe 64 m))
      (dial hd hn he hg ht a b) unitCharge where
  unit i := by cases h : i.2.2.1 <;> norm_num [unitCharge,h,Local.polarity]
  swap _ := Tide.attenuate_swap (c:=unitCharge) (charged 64 m (0 : Fin 1))
  shift k i := near (seats a 64) g k i

include he hg ht in
theorem dense_bound (hb : 0 < β) (hl : 1/2 ≤ m*g^2) (hx : β ≤ 160*m)
    (hq : 0.029 ≤ responseQ hd hn g β m (fun _ => (volume 2 d)⁻¹)) (a : Fin 2) (b : Cycle d) :
    1/10^44*g^2 ≤ Mirror.response β (Crystal.Z (squares 64 tuned g) g β a b) := by
  have hm : 0 < m := Nat.cast_pos.mp (show (0:ℝ) < m by linarith only [hb,hx])
  have ht' : 0 < 18*m*g^2 := by positivity
  obtain ⟨w,h⟩ := Tide.row (d:=d) (n:=2) le_rfl ht'
    (by norm_num; linarith only [hl])
  rw [← mul_one (1/10^44*g^2),← pow_zero (Flow.length d)]
  apply h.force (g:=g) ht' hb (by linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg g),hl])
  obtain ⟨k,rfl⟩ : ∃ k : Cycle d, b = k+1 := ⟨b-1,by abel⟩
  have hp : Tide.BlockPrice (Tide.attenuate (probe 64 m)) (2^2) (2/(80*g)) (1/100) 1 w 2 d := by
    refine h.block (dense_price hm hg) (by norm_num) fun i => ?_
    rw [Tide.attenuate_basic,Tide.amplitude,probe_sum hm]
    have hs := Lattice.strength_pos
    field_simp
    linarith only [Lattice.strength_floor]
  rw [responseQ,← uniform] at hq
  exact Rose.single_stiffness (cut hd hn he hg ht) invol (Tide.attenuate_flip (flip _ _))
    ((absolute hd hn g ht).uniform _) hp le_rfl a (mono_charge hd hn he hg ht a (k+1))
    (Rose.strict_loss (crystal_response he tuned hg hb a (k+1))) (twist hd hn he hg ht a (k+1))
    (by norm_num [Tide.threshold]) (h.signal (Or.inl hq))

end SquareBlock
end Surface
end Plaquette
