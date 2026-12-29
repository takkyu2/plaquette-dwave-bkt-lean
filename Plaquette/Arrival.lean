module

public import Plaquette.Rail
import Mathlib.Tactic.Abel

/-! Nonzero transmission for every thickness of the half box. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Mirror
variable {W : Type} {d : ℕ} [Fintype W] [DecidableEq W]
  {o : Row d W → ℕ} {U : Fin (d+1) → Op (Row d W)}

theorem arrival (ho : Function.Injective o) (hU : ∀ j, Inside o (localRow j) (U j))
    (c : W → ℝ) (w : W) (j : Fin (d+1)) :
    ∃ X, short o j.val X ∧ path (slab o c U) (create o (0,w)) j.val =
      (c w)^j.val • create o (j,w) + X := by
  induction j using Fin.induction with
  | zero => exact ⟨0,short.zero,by simp [path]⟩
  | succ j ih =>
    obtain ⟨X,hx,he⟩ := ih
    obtain ⟨Y,hy,hf⟩ := front ho hU c j w
    refine ⟨_,(hy.smul ((c w)^j.val)).add (across ho hU c hx),?_⟩
    rw [Fin.val_castSucc] at he
    rw [Fin.val_succ,path,he,pow_succ]
    have hi (A B C : Op (Row d W)) (r : ℝ) :
        bracket A (r • B + C) = r • bracket A B + bracket A C := by
      simp only [bracket,mul_add,add_mul,Matrix.smul_mul,Matrix.mul_smul,smul_sub]
      abel
    rw [hi,hf,smul_add,smul_smul,add_assoc]

theorem reach (ho : Function.Injective o) (hU : ∀ j, Inside o (localRow j) (U j))
    (c : W → ℝ) (w : W) :
    let X := path (slab o c U) (create o (0,w)) d
    let Y := (create o (Fin.last d,w))ᵀ
    X*Y + Y*X = (c w)^d • (1 : Op (Row d W)) := by
  obtain ⟨Z,hz,he⟩ := arrival ho hU c w (Fin.last d)
  dsimp only [Fin.val_last] at he hz
  have ha := (hz (Fin.last d,w) le_rfl).2
  have hc := car_mp o ho (Fin.last d,w) (Fin.last d,w)
  rw [ite_eq_left rfl,add_comm] at hc
  dsimp only
  rw [he,add_mul,mul_add,add_add_add_comm,ha,add_zero,Matrix.smul_mul,Matrix.mul_smul,
    ← smul_add,hc]

end Mirror
end Plaquette
