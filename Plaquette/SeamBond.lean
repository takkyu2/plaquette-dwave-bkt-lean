module

public import Plaquette.Faces
public import Plaquette.SignedAngle
public import Plaquette.TwoHalves

/-! Threading a single-particle phase through physical hopping links. -/
@[expose] public section
noncomputable section
open Matrix NormedSpace Finset
open scoped Kronecker Matrix.Norms.Operator
namespace Plaquette
namespace Mirror

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (e : ι ⊕ ι ≃ κ) (r : Signs ι)

def bond (i j : κ) (t k x : ℝ) :=
  t • (phase k x • liftR (hop order i j)) + t • (phase (-k) x • liftR (hop order j i))

theorem bond_eq (i : ι) (g k x : ℝ) :
    (port e r).pushC (link (create order i) g k x) =
      bond (e (.inl i)) (e (.inr i)) (g * r.val i) k x := by
  have ht : (port e r).push ((create order i)ᵀ ⊗ₖ (create order i)ᵀ) =
      r.val i • hop order (e (.inr i)) (e (.inl i)) := by
    rw [kroneckerMap_transpose,Signed.push_transpose,horizontal,transpose_smul,hop,
      transpose_mul,transpose_transpose,hop]
  simp only [link,bond,Pi.add_apply,Pi.smul_apply,wave,map_add,Signed.scale,map_smul,
    Signed.real,horizontal,ht,liftR_smul,smul_comm (phase _ x) (r.val i),smul_smul]

theorem twin_eq (A : Op ι) (x : ℝ) :
    (port e r).pushC (twin A x) = liftR (left e r A + right e r A) := by
  rw [twin,Signed.real,map_add]
  rfl

variable {d : ℕ} {W : Type} [Fintype W] [DecidableEq W]

def alternate (d : ℕ) (s : Signs W) : Signs (Row d W) where
  val := fun i => (-1:ℝ)^i.1.val * s.val i.2
  sq := by intro i; rw [mul_mul_mul_comm,s.sq,← mul_pow]; simp

def strength (g : ℝ) (s : Signs W) (w : W) := g * s.val w

def border (f : Row d W ⊕ Row d W ≃ κ) (s : Signs W) (g k x : ℝ) (j : Fin (d+1)) :=
  ∑ w, bond (f (.inl (j,w))) (f (.inr (j,w))) (strength g s w) k x

def borders (f : Row d W ⊕ Row d W ≃ κ) (s : Signs W) (g x : ℝ) :=
  border f s g (1/2) x 0 + border f s g 0 x (Fin.last d)

theorem border_eq (f : Row d W ⊕ Row d W ≃ κ) (s : Signs W) (g k x : ℝ)
    (j : Fin (d+1)) (hj : Even j.val) :
    (port f (alternate d s)).pushC (face order g k j x) = border f s g k x j := by
  simp only [face,border,Finset.sum_apply,map_sum,bond_eq,alternate,hj.neg_one_pow,
    one_mul,strength]

theorem borders_eq (hd : Even d) (f : Row d W ⊕ Row d W ≃ κ) (s : Signs W) (g x : ℝ) :
    (port f (alternate d s)).pushC (cut order g x) = borders f s g x := by
  rw [cut,Pi.add_apply,map_add,border_eq _ _ _ _ _ _ ⟨0,rfl⟩,
    border_eq _ _ _ _ _ _ hd,borders]

theorem row_state (hd : Even d) (f : Row d W ⊕ Row d W ≃ κ) (s : Signs W)
    (A : Op (Row d W)) (g β x : ℝ) :
    (port f (alternate d s)).pushC (run A (cut order g) β x) =
      exp (β • (liftR (left f (alternate d s) A + right f (alternate d s) A) +
        borders f s g x)) := by
  rw [run,Signed.pushC_exp,Signed.scale,map_add,twin_eq,borders_eq hd]

end Mirror
end Plaquette
