module

public import Plaquette.Cedar
public import Plaquette.Spanning
public import Plaquette.WallHam

/-! Both creation and its transpose belong to a generated algebra. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor Mirror
namespace Plum

variable {I : Type} [Fintype I] [DecidableEq I]
  {S : Subalgebra ℝ (Op I)} {X Y : Op I} {i j k : I} {g : ℝ}

def Both (S : Subalgebra ℝ (Op I)) (X : Op I) := X ∈ S ∧ Xᵀ ∈ S

theorem Both.tr (hx : Both S X) : Both S Xᵀ := ⟨hx.2,by rw [transpose_transpose]; exact hx.1⟩

theorem Both.add (hx : Both S X) (hy : Both S Y) : Both S (X+Y) :=
  ⟨S.add_mem hx.1 hy.1,by rw [transpose_add]; exact S.add_mem hx.2 hy.2⟩

theorem Both.sub (hx : Both S X) (hy : Both S Y) : Both S (X-Y) :=
  ⟨S.sub_mem hx.1 hy.1,by rw [transpose_sub]; exact S.sub_mem hx.2 hy.2⟩

theorem Both.scale (hx : Both S X) (c : ℝ) : Both S (c • X) :=
  ⟨S.smul_mem hx.1 c,by rw [transpose_smul]; exact S.smul_mem hx.2 c⟩

theorem Both.unscale (hg : g ≠ 0) (hx : Both S (g • X)) : Both S X := by
  simpa only [inv_smul_smul₀ hg] using hx.scale g⁻¹

theorem Both.mul (hx : Both S X) (hy : Both S Y) : Both S (X*Y) :=
  ⟨S.mul_mem hx.1 hy.1,by rw [transpose_mul]; exact S.mul_mem hy.2 hx.2⟩

theorem Both.zero : Both S 0 := ⟨S.zero_mem,by rw [transpose_zero]; exact S.zero_mem⟩

theorem Both.sum {J : Type} {s : Finset J} {f : J → Op I}
    (h : ∀ j ∈ s, Both S (f j)) : Both S (∑ j ∈ s, f j) :=
  ⟨S.sum_mem (fun j hj => (h j hj).1),by
    rw [transpose_sum]; exact S.sum_mem fun j hj => (h j hj).2⟩

theorem Both.self (hx : X ∈ S) (h : X.IsSymm) : Both S X := ⟨hx,by rw [h.eq]; exact hx⟩

def Held (S : Subalgebra ℝ (Op I)) (i : I) := Both S (create order i)

theorem Held.occ (hi : Held S i) : Both S (number i) := by
  rw [← occupancy order]
  exact Both.mul hi (Both.tr hi)

theorem Held.all (hi : ∀ i, Held S i) : ∀ X, X ∈ S :=
  fock_induction order S.one_mem S.zero_mem (fun hx hy => S.add_mem hx hy)
    (fun u _ hx => S.smul_mem hx u) (fun hx hy => S.mul_mem hx hy)
    (fun i => (hi i).1) (fun i => (hi i).2)

end Plum
end Plaquette
