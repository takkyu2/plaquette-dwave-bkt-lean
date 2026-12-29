module

public import Plaquette.CoatBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Coordinate and sign changes on arrays of integers and on marked sets, including all finite truncations. -/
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

variable (p : Picture n)

def rotate : Equiv.Perm (Current n) where
  toFun b e := let u := (onBond p).symm e; signed (direction p u.2) (b u)
  invFun b e := signed (direction p e.2) (b (onBond p e))
  left_inv := by intro b;funext e;simp [sign_sq]
  right_inv := by intro b;funext e;simp [sign_sq]

def carry : Equiv.Perm (Part n) := (onBond p).finsetCongr

def change : Equiv.Perm (Tile n) := (carry p).prodCongr ((rotate p).prodCongr (rotate p))

theorem rotate_at (b : Current n) (e : Bond n) :
    rotate p b (onBond p e) = signed (direction p e.2) (b e) := by simp [rotate]

theorem rotate_add (b c : Current n) :
    rotate p (b+c) = rotate p b + rotate p c := by
  funext u
  obtain ⟨e,rfl⟩ := (onBond p).surjective u
  cases h : direction p e.2 <;> simp [rotate_at,Coarse.signed,h,add_comm]

theorem rotate_real (b : Current n) :
    realJ (rotate p b) = turn p (realJ b) := by
  funext i x
  simp [turn,whirl,realJ,rotate,Coarse.signed,Int.cast_ite]

theorem carry_box (A : Part n) (b : Current n) :
    rotate p b ∈ box (carry p A) N ↔ b ∈ box A N := by
  have he (e : Bond n) : rotate p b (onBond p e) = 0 ↔ b e = 0 := by
    cases h : direction p e.2 <;> simp [rotate_at,h,Coarse.signed]
  have hh (e : Bond n) : |rotate p b (onBond p e)| = |b e| := by
    cases h : direction p e.2 <;> simp [rotate_at,h,Coarse.signed]
  rw [mem_box,mem_box]
  refine and_congr ?_ ?_
  · unfold On
    rw [(onBond p).surjective.forall]
    simp only [carry,pass_mem,he]
  rw [(onBond p).surjective.forall]
  simp only [hh]

theorem carry_link : Preserves (onBond p) (near n) := by
  intro e f
  simp only [near,graph,on_seats]
  exact p.band_preserve _ _ _

theorem carry_pieces (A : Part n) : carry p A ∈ pieces n ↔ A ∈ pieces n := by
  simp only [pieces,mem_zones,subset_univ,true_and,carry,(carry_link p).linked]

theorem carry_region (A : Part n) :
    region seats (carry p A) = p.label (region seats A) := by
  ext y
  obtain ⟨x,rfl⟩ := p.site.surjective y
  simp only [mem_region,carry,pass_some,on_seats,Frame.label,pass_mem]

end Coat

end Seed
end Plaquette
