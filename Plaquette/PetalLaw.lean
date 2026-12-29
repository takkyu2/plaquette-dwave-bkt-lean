module

public import Plaquette.PetalStack
public import Plaquette.PetalTransfer

/-! Point-group characters of the two crystal Hamiltonians in the full electronic formulation. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

open Matrix
open scoped Plaquette.Seven
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096


namespace Result
open Iris.Solid

theorem lattice_points : Spec.Result.CrystalWave := by
  constructor
  · intro n d N b
    let p := relabel n d N b
    refine ⟨moveBy p,faithful p,transposeBy p,?_,fun δ g => stack b δ g n d N,
      fun x a => bond_at b x a,fun x => average b x N⟩
    intro x a j s
    have he := creation (relabel n d N b) (x,a,Local.slot j s)
    rw [slot_at,Iris.turn_at] at he
    exact he
  intro n d b
  let p := Twin.across b n d
  refine ⟨moveBy p,faithful p,transposeBy p,?_,?_,Twin.h_at b n d,
    fun x i => Twin.pair b x i,Twin.mean b⟩
  · intro x i j s
    have he := Twin.create_at b (x,i) (Spec.Dimer.slot (![0,2,1,3] j) s)
    have hh : Seven.orbital (Twin.sites b) (Spec.Dimer.slot (![0,2,1,3] j) s) =
        Spec.Dimer.slot (![0,2,1,3] (Iris.action b j)) s := by
      rw [← Twin.corner b]
      exact Seven.orbital_slot _ _ _
    rw [hh] at he
    exact he
  intro x i j s
  have he := Twin.create_at b (x,i) (Spec.Dimer.slot (![4,5,6] j) s)
  have hh : Seven.orbital (Twin.sites b) (Spec.Dimer.slot (![4,5,6] j) s) =
      Spec.Dimer.slot (![5,4,6] j) s := by
    have ht : Twin.sites b (![4,5,6] j) = ![5,4,6] j := by clear he; revert b j; decide
    rw [← ht]
    exact Seven.orbital_slot _ _ _
  rw [hh] at he
  exact he

end Result
end Plaquette
