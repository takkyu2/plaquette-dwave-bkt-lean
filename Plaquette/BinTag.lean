module

public import Plaquette.BinClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! A time-bin profile supported in exactly one thermal block. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open Plaquette.Lattice Plaquette.Lattice.Time Mol.Optic
open NormedSpace Filter Topology
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ]

namespace Bins
variable {N m : ℕ} {β δ : ℝ}

def mark (u : Fin N) (w : Fin m → ℝ) : Tick N m → ℝ
  | none => 0
  | some (v,i) => if v = u then w i else 0

def tag (u : Fin N) (w : Fin m → ℝ) (A : Bool → Sq κ) : Duo κ (Tick N m) :=
  fun b z => mark u w z • A b

theorem on_slot (u : Fin N) (w : Fin m → ℝ) (i : Fin m) : mark u w (some (u,i)) = w i := by
  simp [mark]

theorem diff_slot (w : Fin m → ℝ) {u v : Fin N} (h : v ≠ u)
    {z : Tick N m} (hz : z ∈ slots m v) : mark u w z = 0 := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
  simp [mark,h]

theorem off_film {l : List (Clock N)} {u : Fin N} (w : Fin m → ℝ) (h : some u ∉ l)
    {z : Tick N m} (hz : z ∈ film m l) : mark u w z = 0 := by
  obtain ⟨v,hv,hz⟩ := List.mem_flatMap.mp hz
  cases v with
  | none =>
    simp [times] at hz
    rw [hz];rfl
  | some v =>
    exact diff_slot (v:=v) (u:=u) w (fun e => h (e ▸ hv)) hz

omit [Fintype κ] [DecidableEq κ] in
theorem quiet (b : Bool) (i j : Fin N) (w t : Fin m → ℝ) (A B : Bool → Sq κ)
    (l : List (Clock N)) (hi : some i ∉ l) (hj : some j ∉ l) :
    ∀ z ∈ film m l, ∀ k, frame b (tag i w A) (tag j t B) k z = 0 := by
  intro z hz k
  have he : ∀ c, tag i w A c z = 0 := fun _ => by rw [tag,off_film w hi hz,zero_smul]
  have hf : ∀ c, tag j t B c z = 0 := fun _ => by rw [tag,off_film t hj hz,zero_smul]
  cases b <;> fin_cases k <;> simp [frame,four,he,hf]

theorem tag_jets (H : Sq κ) (β δ : ℝ) (u : Fin N) (w : Fin m → ℝ) (A : Bool → Sq κ) :
    jets (run H β δ) Bool.toNat (tag u w A) (slots m u) = sequence H δ A w := by
  have he : slots m u = (List.ofFn (id : Fin m → Fin m)).map (fun i => some (u,i)) := by
    simp [slots,List.map_ofFn]
  rw [he,jets_map,sequence]
  simp only [tag,on_slot,run,durationAt]

end Bins
end Surface
end Plaquette
