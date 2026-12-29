module

public import Plaquette.BinProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! The exact recurrence for two external fields on a list of equal bins. -/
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

variable {α γ ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty κ]

omit [Nonempty κ] in
theorem jets_map (H : γ → Sq κ) (o : ι → ℕ) (F : ι → γ → Sq κ) (f : α → γ) (l : List α) :
    jets H o F (l.map f) = jets (fun i => H (f i)) o (fun q i => F q (f i)) l := by
  induction l <;> simp_all only [List.map_nil,jets,List.map_cons]

theorem jets_uniform (K : Sq κ) (A : Bool → Sq κ) (r : ℝ) :
    block K Bool.toNat (fun b => r • A b) univ = r^2 • twoHeat K A := by
  have he := route_jets (H:=fun _ : Unit => K) (K:=fun _ => K)
    (F:=fun b _ => A b) (G:=fun b _ => r • A b)
    (AlgHom.id ℝ (Sq κ)) (fun _ => r) Bool.toNat (fun _ => rfl) (fun _ _ => rfl) [()]
  have ht := congrFun he univ
  rw [route_eq,prod_const,card_univ,Fintype.card_bool] at ht
  exact ht.symm

def sequence (H : Sq κ) (δ : ℝ) (A : Bool → Sq κ) {m : ℕ} (w : Fin m → ℝ) :=
  jets (fun _ => (-δ) • H) Bool.toNat (fun b i => w i • A b) (List.ofFn id)

variable (H : Sq κ) (δ : ℝ) (A : Bool → Sq κ) {m : ℕ}

theorem sequence_cons (w : Fin (m+1) → ℝ) :
    sequence H δ A w =
      productRight (sequence H δ A (fun i => w i.succ))
        (block ((-δ) • H) Bool.toNat (fun b => w 0 • A b)) := by
  rw [sequence,List.ofFn_succ,jets,bool_flow]
  have he : List.ofFn (fun i : Fin m => (id i.succ : Fin (m+1))) =
      (List.ofFn (id : Fin m → Fin m)).map Fin.succ := by simp [List.map_ofFn]
  rw [he,jets_map];rfl

theorem block_null (K : Sq κ) (A : Bool → Sq κ) :
    block K Bool.toNat A ∅ = exp K := by
  rw [block,free_flow _ _ _ _ _ (by simp)]
  simp [origin]

omit [Nonempty κ] in
theorem sequence_nil (w : Fin 0 → ℝ) : sequence H δ A w = origin κ Bool := by
  rw [sequence,List.ofFn_zero,jets]

theorem sequence_zero (w : Fin m → ℝ) : sequence H δ A w ∅ = heat H (length m δ) := by
  induction m with
  | zero => simp only [sequence_nil,origin,ite_true,length,Nat.cast_zero,zero_mul,heat_zero]
  | succ m ih =>
    rw [sequence_cons,pr_none,block_null,ih]
    change heat H δ * heat H _ = _
    rw [← heat_add,length,length,Nat.cast_succ,add_mul,one_mul,add_comm]

end Surface
end Plaquette
