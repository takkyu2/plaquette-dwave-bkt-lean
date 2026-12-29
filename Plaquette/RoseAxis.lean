module

public import Plaquette.RoseCharge
public import Plaquette.RoseDrive
public import Plaquette.RoseCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The derivative of the alternating surface combination on a physical seam. -/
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

def force (V : Cut H l F r D a b) (U : S → Pair T) (k : ℕ) :=
  kernel l V.G (fstDot (twins a d U)) (sndDot (twins a d U)) k

omit [Nonempty τ] in
theorem Charge.law {W : Dial V} {c : T → ℝ} (h : Charge V U W c) (k : ℕ) :
    Spin (W k) (rotor V U k) (-force V U k) := by
  apply spinning
  intro s e
  simpa only [Bool.not_not,joint,twins] using (h.front s (!e) k).left (h.back s e k)

def pressure (a : Fin n) (b : Cycle d) (r : T → T) (U : S → Pair T) (s : S) :=
  ∑ t : Alt, stamp (routed a b r) (hit a)
    (fstDot (twins a d U) (s,t)) (sndDot (twins a d U) (s,t))

omit [Fintype S] in
theorem Brief.pressureKit (h : Brief φ a U r P D Y B w) (i : Cycle d) :
    Kit (routed a (i+1) r) (hit a) φ D (toll d Y w) B (active a d U)
      (fstDot (twins a d U)) (sndDot (twins a d U)) (pressure a (i+1) r U) :=
  ⟨separated a d h.sep,fun _ => h.regular _ _ _ _,fun _ => h.regular _ _ _ _,fun _ => rfl⟩

theorem Brief.cap (h : Brief (obs H l F Z) a U r P D Y B w) (hz : 0 < Z)
    {i : Cycle d} (V : Cut H l F r D a (i+1)) :
    ∃ c, Ceiling (fun k => Phase.size (force V U k *ᵥ start V k)/Z) c :=
  (h.pressureKit i).full V.frame V.sends V.orth hz (toll_nn ..) (dot_symm _ _ _)

theorem pressure_limit (V : Cut H l F r D a b) (U : S → Pair T) (Z : ℝ) :
    Tendsto (fun k => valueAt (start V k) Z (force V U k)) atTop
      (𝓝 (∑ s, obs H l F Z (pressure a b r U s))) := by
  have he := joint_sum V.frame V.sends l (fstDot (twins a d U)) (sndDot (twins a d U)) Z
  simp only [pressure,map_sum]
  rw [Fintype.sum_prod_type] at he
  exact he

end Rose
end Surface
end Plaquette
