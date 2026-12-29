module

public import Plaquette.VaporCell
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A finite list of analytic scalar functions controls local traces and both extensive normalizations. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Cellar.Wire
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology Local Duo Beads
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

open Coarse.Sky
namespace Vapor
variable {m n x y K W₀ ε : ℝ} {f g₀ : ℝ → CM κ} {p q : ℝ → ℂ}

theorem germ_exp {u : ℝ → ℝ} (h : Air.Germ x u) : Air.Germ x (fun t => Real.exp (u t)) := by
  obtain ⟨F,hf,he⟩ := h
  refine ⟨fun z => Complex.exp (F z),hf.mono fun _ h => h.cexp,?_⟩
  filter_upwards [he] with t ht
  rw [ht,Complex.ofReal_exp]

def oneNode (P : Tuning) (J : Type) [Fintype J] [DecidableEq J] :=
  P.normalize J * Real.exp ((-P.β) * localEnergy P J)
def oneEdge (P : Tuning) (J O : Type) [Fintype J] [Fintype O] :=
  (Circle.I (P.linkX O) 0)⁻¹ * Real.exp (edgeShift P J O)

theorem node_pos (P : Tuning) (J : Type) [Fintype J] [DecidableEq J] : 0 < oneNode P J :=
  mul_pos (P.normalize_pos J) (Real.exp_pos _)

omit [DecidableEq O] in
theorem edge_pos (h : Regular P J O δ R σ) : 0 < oneEdge P J O :=
  mul_pos (inv_pos.mpr (Circle.center_pos h.linkX_nn)) (Real.exp_pos _)

theorem home_germ (P : Tuning) (σ : ℝ) (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]
    (hl : Matches P.l P.U P.d) : Air.Germ x (fun y => oneNode (vary P σ y) J) := by
  have h₁ : Air.Germ x (detune P.l P.U P.d) := by
    unfold detune
    simp only [div_eq_mul_inv]
    exact ((Air.Germ.const _).add ((Air.Germ.id _).mul (Air.Germ.const _))).mul (Air.Germ.const _)
  have h₂ : Air.Germ x (Cellar.offset P.l P.U P.d) :=
    ((Air.Germ.const _).mul (Air.Germ.id _).sq).sub (Air.Germ.const _)
  unfold oneNode localEnergy driftEnergy
  refine (normalize J P σ hl).mul ?_
  simp only [vary]
  exact germ_exp ((Air.Germ.const _).mul (((Air.Germ.const _).mul
    ((((Air.Germ.const _).mul h₁).mul (Air.Germ.const _)).sub (Air.Germ.const _))).add
        ((Air.Germ.const _).mul ((Air.Germ.const _).mul h₂))))

structure Table (T : (ℝ → ℝ) → Prop) (P : Tuning) (σ : ℝ) (J O : Type)
    [Fintype J] [DecidableEq J] [Fintype O] : Prop where
  volt : T (voltage P)
  off : T (rest P J)
  shift : T (fun y => edgeShift (vary P σ y) J O)
  unit : T (fun y => (vary P σ y).normalize J)
  source : T (fun y => (ampD P.l (vary P σ y).r)⁻¹)
  zero : T (fun y => (Circle.I ((vary P σ y).linkX O) 0)⁻¹)
  node : T (fun y => oneNode (vary P σ y) J)
  nodeInv : T (fun y => (oneNode (vary P σ y) J)⁻¹)
  link : T (fun y => oneEdge (vary P σ y) J O)
  linkInv : T (fun y => (oneEdge (vary P σ y) J O)⁻¹)
  scale : T (fun y => Track.scaleD (vary P σ y))

end Vapor

end Cellar.Wire
end Plaquette
