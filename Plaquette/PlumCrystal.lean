module

public import Plaquette.PlumHalf
public import Plaquette.PlumLayer
public import Plaquette.Crystal64

/-! A unique half-filled ground state in every staggered square crystal. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor Mirror
namespace Plum

variable {I : Type} [Fintype I] [DecidableEq I]
  {S : Subalgebra ℝ (Op I)} {X Y : Op I} {i j k : I} {g : ℝ}

open Surface Surface.Phase Crystal
set_option synthInstance.maxSize 4096

variable {n d : ℕ} {W P E : Type} [Fintype W] [DecidableEq W] [Fintype P] [Fintype E]
  (u : UnitCell W P E)

theorem symmetric (g : ℝ) : (plain u g n d).IsSymm := by
  simp only [IsSymm,plain,home,Crystal.near,transpose_neg,transpose_add,transpose_sum,
    transpose_smul,corr_symm,hub_symm]

theorem conserves (g : ℝ) : Shift (numberHalf _) (plain u g n d) 0 := by
  rw [plain,← neg_one_smul ℝ]
  refine Shift.smul (Shift.add (Shift.sum fun x _ => ?_) ?_) _
  · exact (Shift.sum (fun _ _ => hub_quiet _ _)).add
      (Shift.sum (fun _ _ => (hop_quiet _ _).smul _))
  exact Shift.sum fun _ _ => Shift.sum fun _ _ => Shift.sum fun _ _ => (hop_quiet _ _).smul _

theorem plain_ground (a : Fin n) (b : Crystal.Cycle d) (he : Even d)
    (hu : ∀ i, (u.localEdge i).1 ≠ (u.localEdge i).2) (hg : 0 < g) :
    Half (plain u g n d) := by
  let B := spread u g a (ahead b)
  let s := stripe a W (d:=d)
  let f := layout a W b
  have hh : liftR (plain u g n d) = B.ham s f g 0 := by
    rw [← at_zero u g a b,fold_H]
  have hp := wall_push B s f he (spread_ne u g a hu _) hg.le hh 0 (fun _ : Unit => 1)
    (fun _ => zero_le_one) ()
  rw [wall_rate B s hg.le _ _ (fun _ => zero_le_one),one_smul,neg_one_smul] at hp
  conv_rhs at hp => rw [zero_smul,sub_zero]
  exact ground f (alternate d s) (A := B.piece s g) (T := post d) (r := fun _ => g)
    (a := 0) hp.symm (symmetric u g) (conserves u g)
    (fun _ : Lines (Crystal.Slice a d × W) => hg) (generates B s hg)

theorem square_ground (hn : 0 < n) (he : Even d) (M : ℕ) (δ : ℝ) (hg : 0 < g) :
    Half (plain (squares M δ g) g n d) :=
  plain_ground _ ⟨0,hn⟩ (0 : Crystal.Cycle d) he (Crystal.distinct δ g) hg

end Plum
end Plaquette
