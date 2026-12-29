module

public import Plaquette.MolProgressWord
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The interaction-free intervals are independent of the matching switches. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar
open Plaquette.Cellar.Wire

namespace Cellar.Wire
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology Plaquette.Mol.Cellar.Duo Beads
open scoped Matrix.Norms.L2Operator
variable {V E O J κ : Type} [DecidableEq V] [DecidableEq E] [DecidableEq O] [DecidableEq J]
  [Fintype J] [Fintype κ] [DecidableEq κ]
  {l : Levels} {d U γ β g r a b lam R : ℝ} {M : V → Tag J → Rep κ} {h : Family M}
  {A T : Finset V} {D I : Finset E} {v u : V} {e f : E} {z : E → ℂ} {w : V → ℂ}

variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
open Matrix

variable {L : Seating V J ρ} {X W : V → Sq (Room J)} {Y Z : CM (Fock ρ)}

variable [Fintype O] {G : RouteMap V E} {S : Shifts J O} {P : Tuning} {δ σ : ℝ}
  {f₀ : ℕ → Tag J} {F : V → ℕ → Tag J} {s : V → Seen (Tag J)}
  {C : Batch E (Fock ρ)} {t θ : ℝ} {Q : Sq (Fock ρ × Bool)}

def rest (P : Tuning) (L : Seating V J ρ) (A : Finset V) (Z : CM (Fock ρ)) :=
  (∑ v ∈ A, plant L v (P.freeCell J)) + Z

omit [DecidableEq V] in
theorem rest_actors (P : Tuning) (L : Seating V J ρ) (A : Finset V) (u : ℝ) :
    Within L A (fun _ => waitFor (P.freeCell J) u) := by
  intro v _
  rw [waitFor,plant_exp,map_smul]
  exact ((P.free_here L v).scale _).propagate

omit [DecidableEq E] [DecidableEq O] in
theorem Regular.wind [Nonempty J] (hP : Regular P J O δ R σ)
    (hc : Controlled (plate L) T Z a Q) (hz : Here (plate L) T Z)
    (hd : Disjoint A T) (F : V → ℕ → Tag J) (G : RouteMap V E) (I : Finset E) :
    Free (Session P G L F A T I Q) (fun _ => rest P L A Z) (T.card*a) := by
  rintro t C b s ⟨Y,X,x,hy,hb,hx,he,hp,ht⟩ θ hθ
  have hy' := (hz.scale θ).propagate
  refine ⟨exp (θ • Z)*Y,fun W v => waitFor (P.freeCell J) θ * X W v,x,hy'.mul hy,?_,
    fun W hw => (rest_actors P L A θ).mul (hx _ hw),?_,?_,?_⟩
  · have h₁ := (spent_mul Q _ Y).trans
      (mul_le_mul_of_nonneg_right (hc.propagate hθ) (norm_nonneg _))
    refine (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
  · intro W hw
    have hf : Within L A (fun _ => P.freeCell J) := fun _ _ => P.free_here ..
    dsimp only
    rw [rest,hf.evolve hz hd,he W hw,(rest_actors P L A θ).join
      ((hx W hw).mul (start_within P L F A)) hy'.away hd]
    simp only [Matrix.mul_assoc]
  · exact fun _ hv _ hw => hP.idle_path (hp _ hv _ hw) hθ
  intro v hv U hu W hw hk
  dsimp only
  rw [ht v hv U hu W hw hk]

end Cellar.Wire
end Mol
end Plaquette
