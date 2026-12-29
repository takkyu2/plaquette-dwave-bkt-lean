module

public import Plaquette.SourceLimit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! A change of basis for the physical fermions can scale each external tag separately. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open NormedSpace Filter Topology


variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι] [Fintype ι]

variable {α : Type} [Nonempty κ]


variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] (M : Sq κ →ₐ[ℝ] Sq D)
    (r : ι → ℝ)

def route : Table κ ι →ₗ[ℝ] Table D ι where
  toFun X s := (∏ i ∈ s, r i) • M (X s)
  map_add' := by intro X Y; funext s; simp [smul_add]
  map_smul' := by intro c X; funext s; simp [smul_comm c]

omit [Nonempty κ] [Nonempty D] [DecidableEq ι] [Fintype ι] in
theorem route_eq (X : Table κ ι) (s : Fock ι) :
    route M r X s = (∏ i ∈ s, r i) • M (X s) := rfl

omit [Nonempty κ] [Nonempty D] in
theorem route_drive {H : Sq κ} {K : Sq D} {F : ι → Sq κ} {G : ι → Sq D}
    (o : ι → ℕ) (hh : K = M H) (hf : ∀ i, G i = r i • M (F i)) (X : Table κ ι) :
    route M r (driving H o F X) = driving K o G (route M r X) := by
  funext s
  rw [route_eq,drive,drive,map_add,map_mul,smul_add,hh,route_eq,Matrix.mul_smul,
    map_sum,Finset.smul_sum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [map_smul,map_mul,route_eq,hf,Matrix.smul_mul,Matrix.mul_smul,smul_comm _ (signAt _ _ _),
    smul_smul (r i),mul_prod_erase _ _ hi]

theorem route_jets {H : α → Sq κ} {K : α → Sq D} {F : ι → α → Sq κ} {G : ι → α → Sq D}
    (o : ι → ℕ) (hh : ∀ u, K u = M (H u)) (hf : ∀ i u, G i u = r i • M (F i u))
    (l : List α) : route M r (jets H o F l) = jets K o G l := by
  induction l with
  | nil =>
    funext s
    rw [route_eq,jets,jets,origin,origin]
    split
    · next he => subst s; simp
    · simp
  | cons u l ih =>
    rw [jets,jets,exp_range _ _ _ (LinearMap.continuous_of_finiteDimensional _)
      (route_drive M r o (hh u) (fun i => hf i u)),ih]

theorem route_four {H : α → Sq κ} {K : α → Sq D} {X Y : Duo κ α} {U V : Duo D α}
    (ht : ∀ A, (M A).trace = A.trace) (hh : ∀ u, K u = M (H u)) (l : List α)
    (p q : Bool → ℝ) (hx : ∀ b u, U b u = p b • M (X b u))
    (hy : ∀ b u, V b u = q b • M (Y b u)) :
    quartet K l U V = (p false * p true) * (q false * q true) * quartet H l X Y := by
  let a : Fin 4 → ℝ := ![p false,p true,q false,q true]
  have he : ∀ i u, four U V i u = a i • M (four X Y i u) := by
    intro i u
    fin_cases i
    · exact hx false u
    · exact hx true u
    · exact hy false u
    · exact hy true u
  rw [quartet,quartet,← route_jets M a _ hh he,route_eq,trace_smul,smul_eq_mul,ht]
  simp [a,Fin.prod_univ_succ,mul_assoc]

theorem route_blank {H : α → Sq κ} {K : α → Sq D}
    (ht : ∀ A, (M A).trace = A.trace) (hh : ∀ u, K u = M (H u)) (l : List α) :
    Slice.blank K l = Slice.blank H l := by
  have hh' : ∀ i : Fin 4, ∀ _ : α, (0:Sq D) = (1:ℝ) • M 0 := by simp
  have he := route_jets M (fun _ : Fin 4 => 1) (G := 0) (F := 0) Fin.val hh hh' l
  rw [Slice.blank,Slice.blank,← he,route_eq,prod_empty,one_smul,ht]

end Surface
end Plaquette
