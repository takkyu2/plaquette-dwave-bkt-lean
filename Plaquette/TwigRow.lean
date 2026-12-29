module

public import Plaquette.TwigSide
public import Plaquette.TwigSymm

/-! Only the next vertical bond survives after removing commutators already generated. -/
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

theorem ladder_reach {j : Fin d} (h : Past R' j.castSucc)
    (ha : Fold.slab S g a b ∈ R') (w : Crystal.Slice a d × Bool × Orb) :
    Reach R' (j.castSucc,w) (∑ t, ladder S g a j t) := by
  have hr := Reach.held (h.present w) (Both.self ha (sym_strip S g a b))
  have hv : Reach R' (j.castSucc,w) (vertical S g a d) := by
    have hx := hr.fst (Reach.one.scale _)
    have hp : Reach R' (j.castSucc,w) (∑ x, here S g a b x) :=
      Reach.sum fun x _ => skip_pocket _ _ (fun _ _ _ _ => h.in_row x.1 w _ _) _ _
    have hq : Reach R' (j.castSucc,w) (transversePart S g a b) :=
      Reach.sum fun _ _ => Reach.sum fun x _ =>
        (skip_bus _ _ (fun _ _ _ _ => h.in_row x.1 w _ _) _ _).scale _
    have hy := hx.add hp
    rw [sub_add_cancel] at hy
    exact hy.fst hq
  rw [vertical] at hv
  apply hv.pick j
  intro i hi
  exact Reach.sum fun _ _ => (skip_bus _ _ (fun _ _ _ _ => h.next i hi w _ _) _ _).scale _

theorem one_ladder {j : Fin d} (h : Past R' j.castSucc)
    (ha : Fold.slab S g a b ∈ R') (hg : 0 < g)
    (t : Crystal.Slice a d) (p : Bool) (i : Orb) :
    Reach R' (desk a (j.castSucc,t) p i)
      (bus (desk a (j.castSucc,t)) (desk a (j.succ,t)) S.ξ S.ζ) := by
  have hr := ladder_reach S h ha (t,p,i)
  refine Reach.unscale (mul_ne_zero hg.ne' (left_ne_zero_of_mul_eq_one (s_sq a t))) ?_
  apply hr.pick t
  intro u hu
  refine Reach.scale (skip_bus _ _ ?_ _ _) _
  intro p' q' i' j'
  right
  exact ⟨fun e => hu (congrArg (fun z => z.2.1) e.symm),
    fun e => hu (congrArg (fun z => z.2.1) e.symm)⟩

end Fold
end Dimer
end Mol
end Plaquette
