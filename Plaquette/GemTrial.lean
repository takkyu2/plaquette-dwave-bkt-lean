module

public import Plaquette.GemTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! One vector in the full electronic representation realizes the exact local trial amplitudes. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Gem
open Plaquette.Cellar (Corner pack Separate pack_commute trace_peel tracial)
open Crown
open scoped Kronecker
variable {κ V : Type} [Fintype κ] [DecidableEq κ] [Fintype V]
    {L R : Rep κ} {l : Levels}

variable {M : V × Bool → Rep κ} {μ : Sq κ →ₗ[ℝ] ℝ}

def Prepared (M : V × Bool → Rep κ) (l : Levels) (μ : Sq κ →ₗ[ℝ] ℝ) : Prop :=
  ∀ x A, μ (atCell M l x * A * atCell M l x) = μ A

theorem trial [Nonempty κ] (h : Split M) (l : Levels) :
    ∃ μ, Law μ ∧ Prepared M l μ := by
  classical
  let P := pack univ (atCell M l)
  have ht : 0 < P.trace := productive h univ l
  obtain ⟨i,hi⟩ : ∃ i, P.col i ≠ 0 := by
    by_contra! hx
    have hp : P = 0 := by
      ext i j
      exact congrFun (hx j) i
    rw [hp,trace_zero] at ht
    exact lt_irrefl _ ht
  refine ⟨Beads.vector (P.col i),Beads.vector_law hi,?_⟩
  intro x A
  have a : Projection (atCell M l x) := choice (inner h x) l
  have hx : atCell M l x * P = P := by
    unfold P
    rw [(separate h _ _).left (mem_univ x),← Matrix.mul_assoc,a.idem]
  have he : atCell M l x *ᵥ P.col i = P.col i := by
    funext j
    exact congrFun (congrFun hx j) i
  change _ * (P.col i ⬝ᵥ ((atCell M l x * A * atCell M l x) *ᵥ P.col i)) =
    _ * (P.col i ⬝ᵥ (A *ᵥ P.col i))
  rw [← mulVec_mulVec,he,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,a.symm.eq,he]

variable (h : Split M) (p : Prepared M l μ)
include h p

omit [Fintype V] in
theorem factor (x : V) {B : Sq κ} (hb : Commute B (atCell M l x)) (A C : Sq Bool) :
    μ (((place (M (x,false)) l).op A * (place (M (x,true)) l).op C) * B) =
      cost A C * μ B := by
  let P := atCell M l x
  let X := (place (M (x,false)) l).op A * (place (M (x,true)) l).op C
  have e : P * X * P = cost A C • P := average (inner h x) l A C
  have hp : P * P = P := (choice (inner h x) l).idem
  have hb' : B * P = P * B := hb.eq
  change μ (X * B) = _
  rw [← p x (X*B),← p x B]
  change μ (P * (X * B) * P) = cost A C * μ (P * B * P)
  rw [← Matrix.mul_assoc,Matrix.mul_assoc (P*X),hb',← Matrix.mul_assoc,e,
    Matrix.smul_mul,map_smul,smul_eq_mul,Matrix.mul_assoc,hb',← Matrix.mul_assoc,hp]

omit [Fintype V] in
theorem single (k : Law μ) (x : V) (A C : Sq Bool) :
    μ ((place (M (x,false)) l).op A * (place (M (x,true)) l).op C) = cost A C := by
  simpa only [mul_one,k.one] using factor h p x (Commute.one_left _) A C

end Gem
end Mol
end Plaquette
