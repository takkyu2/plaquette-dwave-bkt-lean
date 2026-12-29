module

public import Plaquette.Struts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The weak graph has degree at most 70 and uses an unmodified
finite 64-square basis. All signs and one-particle embeddings are fixed. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Crystal
open Tensor Local Plaquette.Lattice Mirror
set_option synthInstance.maxSize 4096


variable {n d M : ℕ}


theorem degree_limit (hd : 0 < d) (h : M + 2*n ≤ 70) (z : Piece n d M) :
    (univ.filter fun e => z = start e ∨ z = finish e).card ≤ 70 := by
  let code (e : Strut n d M) : Finset (Piece n d M) := {start e,finish e}
  let candidates (i : Fin M ⊕ (Fin n × Bool)) := ({z,neighbor z i} : Finset (Piece n d M))
  have hi : Function.Injective code := fun _ _ => strut_simple hd
  rw [← card_image_of_injective _ hi]
  have hs : (univ.filter fun e => z = start e ∨ z = finish e).image code ⊆
      univ.image candidates := by
    intro s hs
    obtain ⟨e,he,rfl⟩ := mem_image.mp hs
    rcases mem_filter.mp he with ⟨_,h'⟩
    rcases e with ⟨x,k⟩|⟨a,x,i⟩ <;> rcases h' with rfl|rfl
    · exact mem_image.mpr ⟨.inl k.val.2,mem_univ _,rfl⟩
    · exact mem_image.mpr ⟨.inl k.val.1,mem_univ _,Finset.pair_comm _ _⟩
    · exact mem_image.mpr ⟨.inr (a,false),mem_univ _,rfl⟩
    · refine mem_image.mpr ⟨.inr (a,true),mem_univ _,?_⟩
      simp only [candidates,neighbor,start,finish,previous_step,code]
      exact Finset.pair_comm _ _
  refine (card_le_card hs).trans (card_image_le.trans ?_)
  simpa [Nat.mul_comm n 2] using h

def negative (x : Grid n d) : Bool := if paint x = -1 then true else false

theorem negative_eq (x : Grid n d) : polarity (negative x) = paint x := by
  have he : paint x * paint x = 1 := symbol_sq _ _
  by_cases h : paint x = -1
  · simp [negative,h,polarity]
  have hh : paint x = 1 := by
    have ht : (paint x+1)*(paint x-1)=0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (fun e => h (eq_neg_of_add_eq_zero_left e)))
  norm_num [negative,hh,polarity]

theorem negative_step (x : Grid n d) (a : Fin n) : negative x ≠ negative (step a x) := by
  have h : paint (step a x) = -paint x :=
    symbol_toggle _ a (fun j hj => by rw [step,ite_eq_right hj])
      (by rw [step,ite_eq_left rfl,tone_next]) a.isLt
  intro he
  have hh := congrArg polarity he
  rw [negative_eq,negative_eq,h] at hh
  have hs : paint x * paint x = 1 := symbol_sq _ _
  linarith [show paint x = 0 by linarith,show paint x * paint x = 0 by
    rw [show paint x = 0 by linarith,mul_zero]]

def modesOf (v : Piece n d M) : Orb ↪ Full n d M :=
  ⟨fun i => (v.1,v.2,i),fun _ _ h => congrArg (fun x => x.2.2) h⟩

theorem separate_squares {v w : Piece n d M} (h : v ≠ w) (i j : Orb) :
    modesOf v i ≠ modesOf w j := fun he => h (congrArg (fun x => (x.1,x.2.1)) he)

def sheet (v : Piece n d M) := install (modesOf v) (negative v.1)

theorem sheets_apart {v w : Piece n d M} (h : v ≠ w) : Apart (sheet v) (sheet w) :=
  install_apart _ _ (separate_squares h)

theorem strut_bound (e : Strut n d M) :
    Bound (beam (sheet (start e)) (sheet (finish e))
      (negative (start e).1) (negative (finish e).1)) 16 := by
  rw [sheet,sheet,beam_install _ _ _ _ (fun i => separate_squares (strut_ne e) i i)]
  have hb := Bound.sum_const (fun i => (hop_bound order (modesOf (start e) i)
    (modesOf (finish e) i)).add (hop_bound order (modesOf (finish e) i) (modesOf (start e) i)))
  exact hb.neg.mono (by norm_num [Orb])

def network (hd : 0 < d) (hn : M + 2*n ≤ 70) :
    Net (Fock (Full n d M)) (Piece n d M) (Strut n d M) where
  site := sheet
  outside := fun _ _ h => sheets_apart h
  odd i := negative i.1
  left := start
  right := finish
  sign := mark
  sign_sq := mark_sq
  diff := strut_ne
  simple := fun _ _ h => strut_simple hd h
  degree := degree_limit hd hn
  schur := strut_bound

end Crystal
end Plaquette
