module

public import Plaquette.TwigPush
public import Plaquette.PlumRow

/-! All terms internal to a layer can be removed from the CAR commutator. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice Plum
open Mol.Cellar
namespace Dimer
open Crystal Mirror
set_option synthInstance.maxSize 4096

namespace Fold
open Surface
open Crystal (step)
variable {I : Type} [Fintype I] [DecidableEq I]
  {R : Subalgebra ℝ (Op I)} {n d : ℕ} {g : ℝ} {a : Fin n} {b : Cycle d}

theorem skip_conduit (v w : Orb ↪ I) {x : I}
    (h : ∀ i j, Linked R x (v i) (w j)) (ξ : ℝ) : Reach R x (conduit v w ξ) :=
  Reach.sum fun _ _ => (Reach.sum fun _ _ => Reach.sum fun _ _ =>
    (h _ _).hopping.scale _).scale _

theorem skip_bus (v w : Station I) {x : I}
    (h : ∀ p q i j, Linked R x (v p i) (w q j)) (ξ ζ : ℝ) : Reach R x (bus v w ξ ζ) :=
  Reach.sum fun p _ => Reach.sum fun q _ => (skip_conduit _ _ (h p q) _).scale _

theorem skip_core (v : Orb ↪ I) {x : I} (h : ∀ i j, Linked R x (v i) (v j))
    (l : Levels) (p : ℝ) (σ : Bool) : Reach R x (atCore v l p σ) := by
  have hb (i j) : Reach R x (band v i j) := Reach.sum fun _ _ => (h _ _).hopping.scale _
  have hr : Reach R x (repel v) := Reach.sum fun _ _ => (h _ _).repulsion.scale _
  have hn (i) : Reach R x (number (v i)) := by
    apply Plum.count
    exact (h i i).imp And.left And.left
  have hc (i) : Reach R x (countAt v i) := (hn _).add (hn _)
  rw [structure_core]
  have h₁ := ((hb 0 4).add (hb 1 4)).add ((hb 2 5).add (hb 3 5))
  have h₂ := ((hb 0 6).add (hb 1 6)).add ((hb 2 6).add (hb 3 6))
  have h₃ := ((hb 0 1).sub (hb 2 3)).scale l.d
  have h₄ := (((hc 0).add (hc 1)).sub ((hc 2).add (hc 3))).scale l.μ
  have h₅ := ((hc 4).sub (hc 5)).scale l.α
  exact (hr.scale _).add (((h₁.add (h₂.scale _)).add (((h₃.add h₄).add h₅).scale _)).scale _)

theorem skip_pocket (S : Solid n) (v : Station I) {x : I}
    (h : ∀ p q i j, Linked R x (v p i) (v q j)) (g p : ℝ) :
    Reach R x (pocket S g v p) :=
  (Reach.sum fun r _ => skip_core _ (h r r) _ _ _).sub
    ((skip_conduit _ _ (h false true) _).scale _)

end Fold
end Dimer
end Mol
end Plaquette
