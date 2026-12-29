module

public import Plaquette.Rules
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! Exact reduction of an electronic quadratic form. The two checks verify
intertwining and a resolution of the identity. Neither a spin truncation
nor a conjectured eigenvalue is part of the reduction. -/

@[expose] public section
noncomputable section
open Matrix Finset

namespace Plaquette
namespace Local
open Sparse

def collect {n : ℕ} (f : Fin n → Rw) := (List.finRange n).flatMap f

theorem run_collect {n : ℕ} (f : Fin n → Rw) (x : Word → ℝ) :
    run (collect f) x = ∑ i, run (f i) x := by
  induction n with
  | zero => simp [collect]
  | succ n ih =>
    rw [collect,List.finRange_succ,List.flatMap_cons,List.flatMap_map,run_append,
      Fin.sum_univ_succ]
    exact congrArg _ (ih (f ∘ Fin.succ))

def allFin {n : ℕ} (f : Fin n → Bool) := (List.finRange n).all f

@[simp] theorem allFin_eq {n : ℕ} (f : Fin n → Bool) : allFin f = true ↔ ∀ i, f i = true := by
  simp [allFin]

structure Band where
  size : ℕ
  ne : ℤ
  weight : Fin size → ℤ
  double : Fin size → ℤ
  t : Fin size → Fin size → ℤ
  d : Fin size → Fin size → ℤ

structure Frame where
  b : Band
  cols : Fin b.size → Rw

abbrev Input := Word → ℝ

def lin (a : Rw) (z : ℤ) : Rw := if z = 0 then [] else scale z a
@[simp] theorem run_lin (a : Rw) (z : ℤ) (x : Input) : run (lin a z) x = z * run a x := by
  by_cases h : z = 0 <;> simp [lin,h]

namespace Frame
variable (f : Frame)

def transform (x : Input) (i : Fin f.b.size) := run (f.cols i) x

def expand (v : Fin f.b.size → ℤ) : Rw := collect fun i => lin (f.cols i) (v i)

def inter (i : Fin f.b.size) : Bool :=
  check (scale (f.b.weight i) (subst (f.cols i) unitEdges.row)) (f.expand (f.b.t i)) &&
  check (scale (f.b.weight i) (subst (f.cols i) diagEdges.row)) (f.expand (f.b.d i)) &&
  check (subst (f.cols i) doubles.row) (lin (f.cols i) (f.b.double i)) &&
  check (subst (f.cols i) electrons.row) (lin (f.cols i) f.b.ne)

def interAll : Bool := allFin f.inter

def identRow (s : Word) : Rw :=
  f.expand (fun i => (coeff s.val (f.cols i)) * f.b.weight i)

def form (x y : Input) : ℝ := ∑ i, (f.b.weight i : ℝ) * f.transform x i * f.transform y i

theorem run_expand (a : Fin f.b.size → ℤ) (x : Input) :
    run (f.expand a) x = ∑ i, (a i : ℝ) * f.transform x i := by
  simp only [expand,run_collect,run_lin,transform]

theorem form_dot (x y : Input) : f.form x y = ∑ s, x s * run (f.identRow s) y := by
  simp only [form,identRow,run_expand,Int.cast_mul,Finset.mul_sum]
  rw [sum_comm (s := (univ : Finset Word))]
  refine sum_congr rfl fun i _ => ?_
  change (f.b.weight i : ℝ) * run (f.cols i) x * f.transform y i = _
  rw [run_eq, Finset.mul_sum, Finset.sum_mul]
  exact sum_congr rfl fun s _ => by ring

theorem run_step (a : Rw) (r : Rule) (x : Vec) :
    run (subst a r.row) (readV x) = run a (readV (r.mat *ᵥ x)) := by
  rw [run_subst]
  exact congrArg _ (funext (r.correct x)).symm

theorem actions (h : f.interAll = true) (i : Fin f.b.size) (x : Vec) :
    (f.b.weight i : ℝ) * f.transform (readV (unitEdges.mat *ᵥ x)) i =
      (∑ j, (f.b.t i j : ℝ) * f.transform (readV x) j) ∧
    (f.b.weight i : ℝ) * f.transform (readV (diagEdges.mat *ᵥ x)) i =
      (∑ j, (f.b.d i j : ℝ) * f.transform (readV x) j) ∧
    f.transform (readV (doubles.mat *ᵥ x)) i =
      (f.b.double i : ℝ) * f.transform (readV x) i ∧
    f.transform (readV (electrons.mat *ᵥ x)) i =
      (f.b.ne : ℝ) * f.transform (readV x) i := by
  have hi := (allFin_eq _).mp h i
  simp only [inter,Bool.and_eq_true] at hi
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := hi
  have e₁ := run_check h₁ (readV x)
  have e₂ := run_check h₂ (readV x)
  have e₃ := run_check h₃ (readV x)
  have e₄ := run_check h₄ (readV x)
  rw [run_scale,run_step,run_expand] at e₁ e₂
  rw [run_step,run_lin] at e₃ e₄
  exact ⟨e₁,e₂,e₃,e₄⟩

end Frame

def frameRow (l : List Frame) (s : Word) := l.flatMap (fun f => f.identRow s)
def sumForm (l : List Frame) (x y : Input) := (l.map fun f => f.form x y).sum

theorem sumForm_eq (l : List Frame) (x y : Input) :
    sumForm l x y = ∑ s, x s * run (frameRow l s) y := by
  induction l with
  | nil => simp [sumForm,frameRow]
  | cons a l ih =>
    rw [show sumForm (a::l) x y = a.form x y + sumForm l x y from rfl,ih,a.form_dot]
    simp only [frameRow, List.flatMap_cons,run_append,mul_add, sum_add_distrib]

def coverAt (l : List Frame) (s : Word) : Bool := check (frameRow l s) (scale 144 (atom s))

theorem cover_eq (l : List Frame) (h : ∀ s, coverAt l s = true) (x y : Vec) :
    sumForm l (readV x) (readV y) = 144 * (x ⬝ᵥ y) := by
  rw [sumForm_eq,dotProduct,← Equiv.sum_comp equiv (fun s => x s * y s),Finset.mul_sum]
  refine sum_congr rfl fun s _ => ?_
  have ee : run (frameRow l s) (readV y) = 144 * readV y s := by
    simpa only [run_scale,run_atom,Int.cast_ofNat] using run_check (h s) (readV y)
  rw [ee,mul_left_comm]
  rfl

end Local
end Plaquette
