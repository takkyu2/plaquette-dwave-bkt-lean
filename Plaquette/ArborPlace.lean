module

public import Plaquette.ArborSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Place complete open squares on the torus with a fixed corridor between them. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Arbor
open Filter Topology Harmonic Polymer Seed.Coat Coarse.Choices Veil Angular
open scoped Classical ComplexConjugate
variable {n N M D : ℕ} {a t b c r : ℝ} {F H : Errors n} {A B S T : Part n} {x y z : Site n}
  {j k : Current n} {e f : Bond n} {θ : Bond n → ℝ}

variable {d : ℕ}
def spacing (d : ℕ) := d+2100
def rows (d n : ℕ) := side n / spacing d
abbrev Row (d n : ℕ) := Fin (rows d n)
abbrev Index (d n : ℕ) := Row d n × Row d n

def link {α β γ : Type} (v : α ↪ β) : (α × γ) ↪ (β × γ) where
  toFun e := (v e.1,e.2)
  inj' _ _ he := Prod.ext (v.injective (congrArg Prod.fst he)) (congrArg (@Prod.snd β γ) he)

structure Placement (d n : ℕ) where
  site : Site d ↪ Site n
  step : ∀ e ∈ patch d, site (tip e) = tip (site e.1,e.2)

def Placement.edge (p : Placement d n) : Bond d ↪ Bond n := link p.site
def Placement.area (p : Placement d n) := (patch d).map p.edge
theorem Placement.count (p : Placement d n) : p.area.card = 2*d^2 := by
  rw [Placement.area,card_map,patch_card]

def foot (i : Row d n) := i.val * spacing d
theorem foot_fits (i : Row d n) : foot i + spacing d ≤ side n := by
  rw [foot,← Nat.succ_mul]
  exact (Nat.le_div_iff_mul_le (by unfold spacing;omega : 0 < spacing d)).mp i.isLt

theorem fits (i : Row d n) : foot i + side d ≤ side n := by
  have := foot_fits i
  unfold side spacing at *
  omega

def pin (i : Index d n) : Site d ↪ Site n where
  toFun x := (fitCoord (fits i.1) x.1,fitCoord (fits i.2) x.2)
  inj' _ _ he := Prod.ext ((fitCoord (fits i.1)).injective (congrArg Prod.fst he))
    ((fitCoord (fits i.2)).injective (congrArg Prod.snd he))

def spot (i : Index d n) : Placement d n where
  site := pin i
  step := by
    rintro ⟨x,b⟩ he
    have hx := small_patch he b
    cases b
    · change x.1.val < d at hx
      exact Prod.ext (fit_next (fits i.1) _ hx) (show fitCoord (fits i.2) (x.2+0) =
        fitCoord (fits i.2) x.2 + 0 by simp)
    change x.2.val < d at hx
    exact Prod.ext (show fitCoord (fits i.1) (x.1+0) = fitCoord (fits i.1) x.1 + 0 by simp)
      (fit_next (fits i.2) _ hx)

def part (i : Index d n) := (spot i).area
def row (i : Index d n) (b : Bool) := if b then i.2 else i.1

theorem footprint {i : Index d n} (he : e ∈ part i) (b : Bool) :
    foot (row i b) ≤ (coord b e.1).val ∧
    (coord b e.1).val < foot (row i b)+d := by
  obtain ⟨u,hu,rfl⟩ := mem_map.mp he
  have hx := small_patch hu b
  have ht : (coord b ((spot i).edge u).1).val =
      foot (row i b) + (coord b u.1).val := by
    cases b
    · exact fit_val (fits i.1) u.1.1
    exact fit_val (fits i.2) u.1.2
  rw [ht]
  omega

theorem inside (i : Index d n) : Interior (part i) := by
  intro e he b
  have hh := footprint he b
  have hv := foot_fits (row i b)
  unfold spacing at hv
  have hn : (coord b e.1).val+1 ≠ side n := by omega
  exact ite_eq_right fun h => hn h.2

end Arbor
end Plaquette
