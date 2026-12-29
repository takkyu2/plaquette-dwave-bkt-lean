module

public import Plaquette.FullCompare
public import Plaquette.GasEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Encode a real perturbation current and integer Poisson harmonics as one frequency after the initial heat step. -/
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

abbrev Word (n : ℕ) := Flow n × (Site n → ℤ)

def key (s : ℝ) (w : Word n) :=
  tag (∑ x, w.2 x) (curl (realLetter s w.1)) (imagLetter s w.2)

def letter (s : ℝ) (I : Flow n) (φ : Face n) (w : Word n) : Packet n :=
  gasTerm s I φ w.1 w.2 (reg n 0) • mon (key s w)

structure Local (X : Label n) (w : Word n) : Prop where
  real : Reaches X (margin 0) w.1
  imag : Lives X (margin 0) (Jacobi.z w.2)

variable {w v : Word n}

theorem cast_add (m k : Site n → ℤ) : Jacobi.z (m+k) = Jacobi.z m + Jacobi.z k := by
  funext x
  simp [Jacobi.z]

theorem key_add (s : ℝ) (w v : Word n) : key s (w+v) = key s w + key s v := by
  simp only [key,realLetter,imagLetter,Prod.fst_add,Prod.snd_add,Pi.add_apply,
    sum_add_distrib,cast_add,smul_add,curl_add,tag_add]

theorem Local.mono (g : Local X w) (he : X ⊆ Y) : Local Y w :=
  ⟨fun i => (g.real i).mono le_rfl he,g.imag.mono le_rfl he⟩

theorem Local.add (g : Local X w) (a : Local X v) : Local X (w+v) := by
  refine ⟨fun i => (g.real i).add (a.real i),?_⟩
  rw [Prod.snd_add,cast_add]
  exact g.imag.add a.imag

theorem Local.zero (X : Label n) : Local X 0 := by
  constructor
  · exact fun _ _ h => absurd rfl h
  intro x hx
  simp [Jacobi.z] at hx

theorem Local.sum {α : Type} {A : Finset α} {F : α → Word n}
    (g : ∀ i ∈ A, Local X (F i)) : Local X (∑ i ∈ A, F i) := by
  induction A using Finset.induction_on with
  | empty => rw [sum_empty];exact .zero _
  | @insert i A hi ih =>
    rw [sum_insert hi]
    exact (g i (mem_insert_self ..)).add (ih fun a ha => g a (mem_insert_of_mem ha))

theorem letter_zero (s : ℝ) (I : Flow n) (φ : Face n) : letter s I φ 0 = 1 := by
  have hh : Jacobi.z (0:Site n → ℤ) = 0 := by funext; simp [Jacobi.z]
  have hc : curl (0:Flow n) = 0 := by simp [curl]
  simp [letter,gasTerm,key,realLetter,imagLetter,hh,hc,bare,Height.cost,zero_edge,tag_zero,mon_zero,
    heat_zero]

theorem read_letter (hs : 0 < s) (I : Flow n) (φ : Face n) (w : Word n) :
    act (letter s I φ w) (finish 0) = onScale s I φ w.1 0 w.2 := by
  rw [letter,act_smul,act_mon,finish,key,onScale,closeHeat]
  rw [cook_eq (stock_symm ..)]
  by_cases hh : ∑ x, w.2 x = 0 <;> simp [tag,imag_empty hs,hh]

end Seed
end Plaquette
