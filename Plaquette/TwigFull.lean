module

public import Plaquette.TwigRow
public import Plaquette.TwigDecode

/-! One dimer face contains enough channels to generate every matrix unit. -/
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

variable (S : Solid n) {R' : Subalgebra ℝ (Op (Strip a d))}

theorem ladder_step {j : Fin d} (h : Past R' j.castSucc)
    (ha : Fold.slab S g a b ∈ R') (hg : 0 < g)
    (w : Crystal.Slice a d × Bool × Orb) : Held R' (j.succ,w) := by
  rcases w with ⟨t,p,i⟩
  refine decode S (desk a (j.castSucc,t)) (desk a (j.succ,t)) ?_ ?_
    (one_ladder S h ha hg t) p i
  · exact fun _ _ _ _ he => congrArg (fun z => z.2.2.1) he
  intro _ _ _ _ he
  have hx : j.succ = j.castSucc := congrArg Prod.fst he
  have hh := congrArg Fin.val hx
  simp at hh

theorem strip_full (hg : 0 < g) (ha : Fold.slab S g a b ∈ R')
    (hc : ∀ t k s q, merge (desk a (0,t)) s k q ∈ R') : ∀ X, X ∈ R' := by
  refine Plum.propagate ?_ (fun _ h => ladder_step S h ha hg)
  rintro ⟨t,p,i⟩
  exact source_modes (desk a (0,t)) (fun s k q => hc t k s q) p i

theorem generates (hg : 0 < g) (a : Fin n) (b : Cycle d) :
    Cedar.Generates (Fold.slab S g a b) (panelLink a) :=
  fun _ ha ht => strip_full S hg ha fun t k s q => ht ((false,t),k,s,q)

end Fold
end Dimer
end Mol
end Plaquette
