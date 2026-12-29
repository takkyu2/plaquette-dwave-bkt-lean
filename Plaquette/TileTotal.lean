module

public import Plaquette.TileSet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Regroup the selected connected components as unrestricted sets of marked bonds, before evaluating the Gaussian action. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seed
open scoped Classical
open Matrix Finset Test Polymer Coarse
open Height hiding flat
variable {n j k : ℕ} {X Y : Label n} {o x y : Site n} {s h b p q r : ℝ}
    {I J : Flow n} {ψ φ : Face n} {m : Site n → ℤ}

namespace Coat
open Pool Coarse.Choices Harmonic Filter Topology
variable {a z t l d ε : ℝ} {i N M : ℕ} {w : Winding} {π₀ : Picture n}

variable {F H : Errors n} {G : ℤ → ℝ} {A B : Part n} {u v b c : Current n}

def read (a : ℝ) (x y : Site n) (w : Winding) : Book n →ₗ[ℝ] ℝ where
  toFun f := Finsupp.linearCombination ℝ (Circuit.fixed a x y w) f.coeff
  map_add' P Q := by simp
  map_smul' c P := by simp

theorem read_one (a : ℝ) (x y : Site n) (w : Winding) (b : Current n) (r : ℝ) :
    read a x y w (AddMonoidAlgebra.single b r) = r * Circuit.fixed a x y w b := by
  simp [read]

theorem Inputs.book (hf : Inputs F) (N M : ℕ) (G : ℤ → ℝ) :
    gas (kit n N M).gate (tagged F G) (tiles n N M) =
      total (record N M F G) univ := by
  have ht (r : Tile n) (hr : r ∈ tiles n N M) : r.1 ∈ zones (near n) univ := (mem_tiles.mp hr).1
  rw [(hf.factor G N M).collect,gas_press (p:=Prod.fst) (H:=groups (near n)) _ ht]
  · exact gas_congr (fun A ha => tiles_sum N M (tagged F G) ha) _
  intro r hr r' _
  exact (region_contact (X₀:=seats) (d:=reach 0) (B:=r'.1) (mem_zones.mp (ht r hr)).2.1
    (fun e _ => ⟨_,head_seat e⟩)).symm

def boxwork (a : ℝ) (M : ℕ) (G : ℤ → ℝ) (x y : Site n) (w : Winding)
    (A : Part n) (b : Current n) : ℝ :=
  ∑ v ∈ box A M, (∏ e ∈ A, G (v e)) * Circuit.fixed a x y w (b + v)

theorem Inputs.opened (hf : Inputs F) (a : ℝ) (N M : ℕ) (G : ℤ → ℝ)
    (x y : Site n) (w : Winding) :
    (kit n N M).sums a load (store F G) x y w =
      ∑ A ∈ univ.powerset, ∑ b ∈ box A N, F A b * boxwork a M G x y w A b := by
  have he : (kit n N M).sums a load (store F G) x y w =
      read a x y w (gas (kit n N M).gate (tagged F G) (tiles n N M)) := by
    rw [gas,map_sum]
    refine sum_congr rfl fun S _ => ?_
    by_cases h : Fits (kit n N M).gate S
    · simp only [Circuit.money,Polymer.term,h,ite_true,tagged,AddMonoidAlgebra.prod_single,read_one]
    simp [Circuit.money,Polymer.term,h]
  rw [he,hf.book]
  simp only [Polymer.total,record,map_sum,tagged,read_one,load,store,boxwork,mul_sum,mul_assoc]

end Coat

end Seed
end Plaquette
