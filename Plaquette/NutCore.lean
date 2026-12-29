module

public import Plaquette.NutScalar
public import Plaquette.NutSingle
public import Plaquette.TwigGround
public import Plaquette.PrismMirror

/-! The two seven-site molecules respect the same total-spin generators. -/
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

open Nut

def spinSites (n d : ℕ) (x : Index n d × Fin 7) (s : Bool) : Sites n d :=
  (x.1,Seven.slot x.2 s)

theorem split_spins : Separate (spinSites n d) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ s t he
  simp only [spinSites,Prod.mk.injEq] at he
  have hs : (i,s) = (j,t) := Seven.slot_injective he.2
  simp only [Prod.mk.injEq] at hs
  simp [he.1,hs.1,hs.2]

theorem spin_core (z : Index n d) (l : Levels) (p : ℝ) (σ : Bool) :
    Nut.Scalar (spinSites n d) (atCore (atMol z) l p σ) := by
  have hb (i j) : Nut.Scalar (spinSites n d) (band (atMol z) i j) := by
    exact Nut.Scalar.two split_spins (z,i) (z,j) (-1)
  have hr : Nut.Scalar (spinSites n d) (repel (atMol z)) :=
    Nut.Scalar.sum fun i _ => (Nut.Scalar.repulsion split_spins (z,i)).scale _
  have hc (i) : Nut.Scalar (spinSites n d) (countAt (atMol z) i) :=
    Nut.Scalar.density split_spins (z,i)
  rw [structure_core]
  have h₁ := ((hb 0 4).add (hb 1 4)).add ((hb 2 5).add (hb 3 5))
  have h₂ := ((hb 0 6).add (hb 1 6)).add ((hb 2 6).add (hb 3 6))
  have h₃ := ((hb 0 1).sub (hb 2 3)).scale l.d
  have h₄ := (((hc 0).add (hc 1)).sub ((hc 2).add (hc 3))).scale l.μ
  have h₅ := ((hc 4).sub (hc 5)).scale l.α
  exact (hr.scale _).add (((h₁.add (h₂.scale _)).add (((h₃.add h₄).add h₅).scale _)).scale _)

theorem spin_conduit (x y : Index n d) (ξ : ℝ) :
    Nut.Scalar (spinSites n d) (conduit (atMol x) (atMol y) ξ) := by
  have he (i j : Fin 7) (u : ℝ) :
      Nut.Scalar (spinSites n d) (∑ b, u • corrHop (x,Seven.slot i b) (y,Seven.slot j b)) := by
    exact Nut.Scalar.two split_spins (x,i) (y,j) u
  rw [conduit,Fintype.sum_sum_type]
  refine Nut.Scalar.add ?_ ?_
  · rw [Fintype.sum_prod_type]
    refine Nut.Scalar.sum fun k _ => ?_
    simp only [weight,channel,factor,prong,pinEnd,atMol,
      ← Finset.smul_sum]
    apply Nut.Scalar.scale
    rw [sum_comm]
    refine Nut.Scalar.sum fun i _ => ?_
    rw [sum_comm]
    exact Nut.Scalar.sum fun j _ => he _ _ _
  simp only [weight,channel,factor,prong,atMol,
    Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,zero_mul,mul_zero,zero_smul,
    zero_add,one_mul,one_smul]
  rw [← Equiv.sum_comp Seven.Prism.seats,Fintype.sum_prod_type]
  exact Nut.Scalar.sum fun i _ => he i i ξ

end Fold
end Dimer
end Mol
end Plaquette
