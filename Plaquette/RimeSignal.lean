module

public import Plaquette.RimeSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! From a spatial average to the two opposite faces at quadratic cost. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

open Crystal Canopy
variable {n d : ℕ} {T : Type} [DecidableEq T] [Fintype T] {r : T → T}
    {a : Fin n} {b : Cycle d} {A : Pair T}
variable {τ α : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ]
    {H : α → Sq τ} {l : List α} {F : Grid n d × T → Duo τ α} {D Z : ℝ}
    {S : Type} [Fintype S] {U : S → Pair T}
open Mirror
open Flow (length length_pos)

variable {P Y B w : ℝ} {φ : Form (Grid n d × T)}
open Matrix Filter Topology
open Phase (sn cs size)
variable {V : Cut H l F r D a b}


variable (W : ∀ i k, Cut H l F r D i k) (hr : Function.Involutive r) (ha : Flip r A)
    (hp : UniformBound H l F (tint A) P Z) (hv : Size (tint A) P D n d Y w)
    (hn : 2 ≤ n) (a : Fin n)
include W hr ha hp hv hn

theorem plane_mean (i j : Cycle d) :
    signal (obs H l F Z) A ≤ probe (obs H l F Z) (layers a d A) i j false +
      Real.exp 4 * Y^2 * (w*w) := by
  have he := sum_le_sum (s:=univ) fun u _ => sum_le_sum (s:=univ) fun v _ =>
    exchange W hr ha hp hv hn a u v i j false
  rw [signal,← flat_mean a]
  simp only [mean,map_smul,map_sum,smul_mul_assoc,mul_smul_comm,smul_eq_mul]
  rw [Finset.sum_mul,map_sum]
  simp only [Finset.mul_sum,map_sum]
  simp only [probe,sum_const,card_univ,nsmul_eq_mul,Flow.length_card] at he
  have ht := length_pos d
  simp only [← Finset.mul_sum]
  rw [inv_mul_le_iff₀ ht,inv_mul_le_iff₀ ht]
  exact he

theorem single_force (i : Cycle d) (V : Cut H l F r D a (i+1)) {p : ℝ}
    (h : p + 2*(Real.exp 4 * Y^2 * (w*w)) ≤ signal (obs H l F Z) A) :
    2*p ≤ obs H l F Z (pressure a (i+1) r (fun _ : Unit => A) ()) := by
  rw [pressure_eq i () hr ha]
  have he : 2*p = ∑ _ : Bool, p := by simp [two_mul]
  rw [he]
  apply sum_le_sum
  intro m _
  have hu := plane_mean W hr ha hp hv hn a (leftAt i m) (rightAt i (!m))
  have hm := exchange W hr ha hp hv hn a (leftAt i m) (rightAt i (!m))
    (leftAt i m) (rightAt i m) true
  have ht := image i V hp.part hr ha m
  linarith only [hu,hm,ht,h]

end Rose
end Surface
end Plaquette
