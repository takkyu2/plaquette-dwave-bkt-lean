module

public import Plaquette.NutScalar
public import Plaquette.NutSingle
public import Plaquette.PlumCrystal
public import Plaquette.Parity

/-! Total-spin invariance for all hopping terms in the square crystal. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor Mirror
namespace Nut

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]
  {v : X → Bool → I} {H G : Op I}

open Crystal
variable {M n d : ℕ} {δ g : ℝ}

def sq (n d M : ℕ) (x : Grid n d × Position M) (s : Bool) : Modes n d (Tile M) :=
  (x.1,x.2.1,Local.slot x.2.2 s)

theorem independent : Separate (sq n d M) := by
  rintro ⟨x,i,j⟩ ⟨y,k,l⟩ s t he
  simp only [sq,Prod.mk.injEq] at he
  have hs : (j,s) = (l,t) := Local.slot_injective he.2.2
  simp only [Prod.mk.injEq] at hs
  simp [he.1,he.2.1,hs.1,hs.2]

theorem hop_sum (x y : Grid n d) (i k : Fin M) (t : ℝ) :
    Scalar (sq n d M) (∑ v : Local.Orb, t • corrHop (x,i,v) (y,k,v)) := by
  rw [← Local.spin_sum]
  refine Scalar.sum fun j _ => ?_
  rw [← smul_add]
  exact (Scalar.bond independent (x,i,j) (y,k,j)).scale t

theorem plane (x : Grid n d) : Scalar (sq n d M) (home (squares M δ g) x) := by
  rw [home,Fintype.sum_sum_type]
  refine Scalar.add (Scalar.sum fun p _ => Scalar.repulsion independent (x,p)) (Scalar.add ?_ ?_)
  · rw [Fintype.sum_prod_type]
    refine Scalar.sum fun i _ => ?_
    rw [Fintype.sum_prod_type]
    refine Scalar.sum fun j _ => ?_
    rcases j with j|j
    · exact Scalar.two independent (x,i,(ends (.inl j)).1) (x,i,(ends (.inl j)).2) (paint x*1)
    exact Scalar.two independent (x,i,(ends (.inr j)).1) (x,i,(ends (.inr j)).2) (paint x*δ)
  rw [Fintype.sum_prod_type]
  exact Scalar.sum fun p _ => hop_sum x x p.val.1 p.val.2 (paint x * g)

theorem spin_square : Scalar (sq n d M) (plain (squares M δ g) g n d) := by
  rw [plain,← neg_one_smul ℝ]
  refine Scalar.scale (Scalar.add (Scalar.sum fun _ _ => plane _) (Scalar.sum fun i _ =>
    Scalar.sum fun x _ => ?_)) _
  rw [Crystal.near,Fintype.sum_prod_type]
  exact Scalar.sum fun k _ => hop_sum (Crystal.step i x) x k k (g * direction i x)

theorem square (hn : 0 < n) (he : Even d) (M : ℕ) (δ : ℝ) (hg : 0 < g) :
    Pure (sq n d M) (plain (squares M δ g) g n d) :=
  ground_pure independent spin_square (Plum.square_ground hn he M δ hg)

end Nut
end Plaquette
