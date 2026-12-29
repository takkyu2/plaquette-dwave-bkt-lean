module

public import Plaquette.NormalBeams
public import Plaquette.Rules
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The 3D 64-square staggered crystal and its two-dimensional restriction. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Crystal
open Mirror
set_option synthInstance.maxSize 4096

abbrev Tile (M : ℕ) := Fin M × Local.Orb
abbrev Position (M : ℕ) := Fin M × Fin 4
abbrev Pair (M : ℕ) := {ij : Fin M × Fin M // ij.1 < ij.2}
abbrev LocalLinks (M : ℕ) :=
  (Fin M × (Fin 4 ⊕ Fin 2) × Bool) ⊕ (Pair M × Local.Orb)

def ends : Fin 4 ⊕ Fin 2 → Fin 4 × Fin 4
  | .inl i => (i,i+1)
  | .inr i => (⟨i.val,by omega⟩,⟨i.val+2,by omega⟩)

theorem ends_ne (j : Fin 4 ⊕ Fin 2) : (ends j).1 ≠ (ends j).2 := by
  cases j with
  | inl i => fin_cases i <;> decide
  | inr i => fin_cases i <;> decide

def squares (M : ℕ) (δ g : ℝ) : UnitCell (Tile M) (Position M) (LocalLinks M) where
  onsite p := ((p.1,Local.slot p.2 false),(p.1,Local.slot p.2 true))
  localEdge
    | .inl (a,j,σ) => ((a,Local.slot (ends j).1 σ),(a,Local.slot (ends j).2 σ))
    | .inr (p,i) => ((p.val.1,i),(p.val.2,i))
  amplitude
    | .inl (_,.inl _,_) => 1
    | .inl (_,.inr _,_) => δ
    | .inr _ => g

variable {n d M : ℕ}

theorem distinct (δ g : ℝ) (i : LocalLinks M) :
    ((squares M δ g).localEdge i).1 ≠ ((squares M δ g).localEdge i).2 := by
  rcases i with ⟨a,j,σ⟩|⟨p,v⟩
  · intro he
    have hs : ((ends j).1,σ) = ((ends j).2,σ) := Local.slot_injective (congrArg Prod.snd he)
    exact ends_ne j (congrArg Prod.fst hs)
  · exact fun he => p.property.ne (congrArg Prod.fst he)

def pair (x : Grid n d) (a : Fin M) :=
  D order (fun i σ => (x,a,Local.slot i σ))

def totalPair (M : ℕ) (x : Grid n d) := ((M:ℝ)⁻¹) • ∑ a : Fin M, pair x a

theorem crystal_response [NeZero M] (hd : Even d) (δ : ℝ)
    {g β : ℝ} (hg : 0 < g) (hb : 0 < β) (a : Fin n) (b : Cycle d) :
    StrictResponse β (Z (squares M δ g) g β a b) :=
  Crystal.response a b _ hd (distinct _ _) hg hb

def stiffness3 (m : ℕ) (δ g β : ℝ) (a : Fin 3) (b : Cycle (2*m)) :=
  (↑(2*(2*m+1) : ℕ) : ℝ)⁻¹ * Mirror.response β (Z (squares 64 δ g) g β a b)

def stiffness2 (m : ℕ) (δ g β : ℝ) (a : Fin 2) (b : Cycle (2*m)) :=
  Mirror.response β (Z (squares 64 δ g) g β a b)

theorem positive3 (m : ℕ) (δ : ℝ) {g β : ℝ} (hg : 0 < g) (hb : 0 < β)
    (a : Fin 3) (b : Cycle (2*m)) : 0 < stiffness3 m δ g β a b :=
  mul_pos (by positivity)
    (crystal_response (M := 64) (even_two_mul m) δ hg hb a b).positive

theorem positive2 (m : ℕ) (δ : ℝ) {g β : ℝ} (hg : 0 < g) (hb : 0 < β)
    (a : Fin 2) (b : Cycle (2*m)) : 0 < stiffness2 m δ g β a b :=
  (crystal_response (M := 64) (even_two_mul m) δ hg hb a b).positive

end Crystal
end Plaquette
