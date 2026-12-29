module

public import Plaquette.MolVaporBase
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Holomorphic variation and a common bound for a cell and its scalar trace. -/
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

open Coarse.Sky
open Plaquette.Cellar.Wire.Vapor
namespace Vapor
variable {m n x y K W₀ ε : ℝ} {f g₀ : ℝ → CM κ} {p q : ℝ → ℂ}

def cellFee (P : Tuning) (J : Type) [Fintype J] (K : ℝ) :=
  fixedFee P J + K*voltFee J + K*1

omit [DecidableEq J] in
theorem cell [Nonempty κ] [Nonempty J] (hl : Matches P.l P.U P.d)
    (h₁ : Air.Holds x r K (voltage P)) (h₂ : Air.Holds x r K (rest P J))
    (H : Tag J → Rep κ) (hh : Back H) :
    Mat r (cellFee P J K) (fun t => tint κ (Intra.exact H P.l P.U P.d (x+t) P.g P.β)) := by
  have h₃ := Mat.const (r:=r) ((tint_short _).trans (fixed_bound P hl H))
  have h₄ := Mat.smul h₁ (Mat.const ((tint_short _).trans (volt_bound H)))
  have h₅ := Mat.smul h₂ (Mat.const (norm_one (α:=CM κ)).le)
  exact ((h₃.add h₄).add h₅).congr fun t => by
    rw [actual _ _ hh,map_add,map_add,map_smul,map_smul,map_one,Complex.coe_smul,Complex.coe_smul]

theorem single (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]
    (P : Tuning) (σ : ℝ) (hl : Matches P.l P.U P.d) :
    Air.Germ x (fun y => (vary P σ y).singleZ J) := by
  obtain ⟨M,_,hm⟩ := (voltage_germ (x:=x) P).hold
  obtain ⟨N,_,hn⟩ := (rest_germ (x:=x) P J).hold
  obtain ⟨r,hr,h₁,h₂⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
    (hm.and hn)).exists
  have hc := (cell hl (bigger h₁ (le_max_left M N)) (bigger h₂ (le_max_right M N)) (chair J) (chair_ok J)).heat.read
  refine Air.Holds.germ (R:=r) (M:=Fintype.card (Room J)*Real.exp (cellFee P J (max M N))) ?_ hr
  exact hc.congr fun t _ => by rw [← tint_exp,tint_trace];rfl

theorem normalize (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]
    (P : Tuning) (σ : ℝ) (hl : Matches P.l P.U P.d) :
    Air.Germ x (fun y => (vary P σ y).normalize J) := by
  have hh := (single (x:=x) J P σ hl).inv ((vary P σ x).singleZ_pos J).ne'
  simp only [Tuning.normalize,div_eq_mul_inv]
  exact (Air.Germ.const _).mul hh

end Vapor

end Cellar.Wire
end Mol
end Plaquette
