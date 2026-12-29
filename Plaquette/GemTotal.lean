module

public import Plaquette.GemNumbers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Exact extensive energy of the molecular trial state on a periodic grid. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Gem
open Plaquette.Cellar (Corner pack Separate pack_commute trace_peel tracial)
open Crown
open scoped Kronecker
variable {κ V : Type} [Fintype κ] [DecidableEq κ] [Fintype V]
    {L R : Rep κ} {l : Levels}

open Stellar
def pieces (M : V × Bool → Rep κ) (l : Levels) (x : V) : Tile κ :=
  fun b => place (M (x,b)) l

variable {M : V × Bool → Rep κ} {μ : Sq κ →ₗ[ℝ] ℝ}
variable (h : Split M) (p : Prepared M l μ) (k : Law μ)
include h

omit [Fintype V] in
theorem split_spin (l : Levels) : Distinct (flatMap (pieces M l)) :=
  fun _ _ e _ _ => Duo.place_comm (h e) l _ _

include p k
omit [Fintype V] in
theorem self_xy (x : V) : aVal μ (pieces M l x) = 0.21 := by
  rw [aVal,inside,xy,lateral,map_add]
  simp only [pieces,single h p k]
  rw [home_values.1]
  norm_num

omit [Fintype V] in
theorem self_zz (x : V) : zVal μ (pieces M l x) = 0.08 := by
  simp only [zVal,inside,Stellar.zz,long,pieces,single h p k,home_values.2]
  norm_num

omit [Fintype V] in
theorem out_xy {x y : V} (e : x ≠ y) (t : Bool) :
    bVal μ (pieces M l x) (pieces M l y) t = if t then 0 else 0.1088 := by
  cases t <;> simp only [bVal,Stellar.joint,xy,lateral,map_add,pieces,inter h p k e,
    (mean_values _).1,(mean_values _).2.1,coherence_sq,ite_true,Bool.false_eq_true,
    ite_false] <;> norm_num

omit [Fintype V] in
theorem out_zz {x y : V} (e : x ≠ y) (t : Bool) :
    qVal μ (pieces M l x) (pieces M l y) t = 0 := by
  cases t <;> simp [qVal,Stellar.joint,Stellar.zz,long,pieces,inter h p k e,(mean_values _).2.2]

variable {D : Type} [Fintype D] [Nonempty D] (G : Compass V D)

theorem product_energy (j v w r : ℝ) :
    Stellar.energy j v w r (G.readings (pieces M l) μ) =
    Stellar.trial j v w r * Fintype.card V := by
  have ne (a : D) (x : V) : x ≠ G.T a x := by
    have ha := G.distinct a x
    exact fun e => (show (none : Hub) ≠ some (false,false) by decide)
      (ha (show survey G.T G.r a x none = survey G.T G.r a x (some (false,false)) from e))
  simp only [Stellar.energy,Compass.readings,Compass.nearby,self_xy h p k,self_zz h p k,
    out_xy h p k (ne _ _),out_zz h p k (ne _ _),sum_const,card_univ,nsmul_eq_mul,
    ite_true,Bool.false_eq_true,ite_false,Stellar.trial]
  field_simp
  ring

end Gem
end Mol
end Plaquette
