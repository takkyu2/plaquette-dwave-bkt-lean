module

public import Plaquette.FrostPrice
public import Plaquette.FrostParity
public import Plaquette.CutTrace
public import Plaquette.WatchBeam

/-! The molecular electronic cut for spatial comparison. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol.Dimer.Fold.Frost
open Matrix Tensor Plaquette.Lattice Surface Crystal Mirror Surface.Bins Mol.Optic
open scoped Plaquette.Seven Kronecker Matrix.Norms.L2Operator
set_option synthInstance.maxSize 4096
variable {n d R K N m : ℕ} {g β δ : ℝ} {X ι κ : Type}
    [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

open Crystal.Canopy

theorem route_eq (a : Fin n) (b : Cycle d) :
    routed a b (switch (m:=m) (N:=N)) = twirl (cells a b) := by
  funext c i
  cases c <;> simp [twirl,routed,switch]

variable (S : Solid n) (hd : 0 < d) (he : Even d) (hg : 0 < g) (w : Window N m δ β)
include he hg w in
theorem molecularFrame (a : Fin n) (b : Cycle d) :
    Grove.Frame (Bins.run ((S.transfer hd).total g) β δ) (ink S.l δ stage)
      (panel S a b g β δ N m) (Mirror.parity (Strip a d))
      (ink S.l δ (desk a)) (routed a b switch) := by
  rw [route_eq]
  refine ⟨divide_label (divide_cells a b),board_grade ..,ink_odd _ _ _,?_⟩
  refine ⟨(foldMap a b).push,(foldMap a b).traceR,Fold.generator S a b hd he hg w.mesh w.le,?_⟩
  intro c i
  exact ⟨fun _ => multiplier c i.2.2.1 (tint a i.1),multiplier_sq (tint_sq a i.1) c i.2.2.1,
    send_ink a b _ _ c i⟩

def cut (a : Fin n) (b : Cycle d) : Cut (Bins.run ((S.transfer hd).total g) β δ)
    (circle N m) (ink S.l δ stage) switch (Optic.metric δ S.ξ S.ζ g) a b where
  K := Fock (Strip a d)
  C := Gate a d
  A := panel S a b g β δ N m
  P := Mirror.parity _
  B := ink S.l δ (desk a)
  G := feed S a g δ
  frame := molecularFrame S hd he hg w a b
  orth := feed_metric S a hg w.mesh.fine N m d
  sends := feed_coupled S a b hg w.mesh.fine β

end Mol.Dimer.Fold.Frost
end Plaquette
