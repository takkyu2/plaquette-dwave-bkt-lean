module

public import Plaquette.ElbowLimit
public import Plaquette.ElbowShape
public import Plaquette.GraftModels
public import Plaquette.StemModel

/-! Selecting the first copy exactly on the specified set of joints. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Elbow
open Track Square Crown
set_option synthInstance.maxSize 4096
variable {m n r d : ℕ} {f g : ℕ → Copy m}

def tape (r : ℕ) (f g : ℕ → Copy m) (X : Finset (Site n)) (v : Point n r) :=
  if v.2 = none ∧ v.1 ∈ X then f else g

theorem tape_joint (r : ℕ) (f g : ℕ → Copy m) (X : Finset (Site n)) (x : Site n) :
    tape r f g X (joint r x) = if x ∈ X then f else g := by
  simp [tape,joint]

theorem tape_mid (f g : ℕ → Copy m) (X : Finset (Site n)) (e : Bond n) (i : Fin r) :
    tape r f g X (middle e i) = g := by
  simp [tape,middle]

theorem tape_fresh {N : ℕ} (hf : Fresh f N) (hg : Fresh g N)
    (X : Finset (Site n)) (v : Point n r) : Fresh (tape r f g X v) N := by
  unfold tape
  split <;> assumption

theorem tape_map (k : Arbor.Placement d n) (r : ℕ) (f g : ℕ → Copy m)
    (X : Finset (Site d)) (v : Point d r) :
    tape r f g (X.map k.site) (Graft.vertex k r v) = tape r f g X v := by
  change (if v.2 = none ∧ k.site v.1 ∈ X.map k.site then f else g) = _
  simp [tape]


end Elbow
end Plaquette
