module

public import Plaquette.TideParity
import Mathlib.Tactic.FinCases

/-! Translating a marked subinterval and taking the square root of a thermal gap. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace Tide
set_option synthInstance.maxSize 4096

variable {I J κ α γ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype κ] [DecidableEq κ]

open Grove
variable {H : α → Sq κ} {l : List α} {F : I → Duo κ α}
open Rose
variable {Z : ℝ} {G : J → Duo κ α} {e g : I ↪ J}

open Crystal
variable {S : Type} {d : ℕ} {φ : Form J} {V : S → Planes J d}
    {U : Planes I d} {E : I → I → Sq κ} {f : S → (I ↪ J)}

open Lattice.Time (heat heat_zero heat_add heat_tr)
variable {K : Sq κ} {D : α → ℝ} {w : γ → ℝ}
    {A : I → Duo κ γ} {v : List γ}

def stage (K : Sq κ) (D : α → ℝ) (z : α) := (-D z) • K

theorem bare (K : Sq κ) (D : α → ℝ) (l : List α) :
    bareProduct (stage K D) l = heat K (l.map D).sum := by
  induction l with
  | nil => simp [bareProduct,heat_zero]
  | cons z l ih => rw [bareProduct,List.map_cons,List.sum_cons,heat_add,ih]; rfl

theorem root (hk : K.IsSymm) (t : ℝ) :
    ∃ M, heat K t = M * Mᵀ := by
  refine ⟨heat K (t/2),?_⟩
  rw [heat_tr,hk.eq,← heat_add,add_halves]

theorem jets_on {C B : γ → Sq κ} {P Q : I → γ → Sq κ} (o : I → ℕ) (l : List γ)
    (hc : ∀ z ∈ l, C z = B z) (hp : ∀ z ∈ l, ∀ i, P i z = Q i z) :
    jets C o P l = jets B o Q l := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    rw [jets,jets,hc z (by simp),show (fun i => P i z) = fun i => Q i z from funext (hp z (by simp)),
      ih (fun y hy => hc y (by simp [hy])) (fun y hy => hp y (by simp [hy]))]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem slide (K : Sq κ) (x : γ → α) (hd : ∀ z ∈ v, D (x z) = w z)
    (hg : ∀ z ∈ v, ∀ i b, G (e i) b (x z) = A i b z) (i j : I) :
    raw (stage K D) G e (v.map x) i j = entry (stage K w) v A i j := by
  rw [raw,entry,pair,pair,jets_map]
  refine congrFun ?_ univ
  refine jets_on _ _ (fun z hz => by simp [stage,hd z hz]) ?_
  intro z hz k
  fin_cases k <;> first | exact hg z hz i false | exact hg z hz i true |
    exact hg z hz j false | exact hg z hz j true

end Tide
end Surface
end Plaquette
