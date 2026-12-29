module

public import Plaquette.Slab
import Mathlib.Tactic.Abel

/-! At the earliest arrival the coefficient is the product of the
hopping matrix elements on the straight line. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Mirror
variable {W : Type} {d : ℕ} [Fintype W] [DecidableEq W]

def tunnel (o : Row d W → ℕ) (c : W → ℝ) (j : Fin d) :=
  ∑ w, c w • (hop o (j.succ,w) (j.castSucc,w) + hop o (j.castSucc,w) (j.succ,w))

def slab (o : Row d W → ℕ) (c : W → ℝ) (U : Fin (d+1) → Op (Row d W)) :=
  (∑ j, U j) + ∑ j : Fin d, tunnel o c j

variable {o : Row d W → ℕ} {c : W → ℝ} {U : Fin (d+1) → Op (Row d W)}
  {X : Op (Row d W)} {k : ℕ}

theorem support (o : Row d W → ℕ) (c : W → ℝ) (j : Fin d) :
    Inside o (bridge j) (tunnel o c j) :=
  Inside.sum fun _ _ => ((Inside.hopping (.inr rfl) (.inl rfl)).add
    (Inside.hopping (.inl rfl) (.inr rfl))).scale _

theorem kick (ho : Function.Injective o) (c : W → ℝ) (j : Fin d) (w : W) :
    bracket (tunnel o c j) (create o (j.castSucc,w)) = c w • create o (j.succ,w) := by
  have he : j.succ ≠ j.castSucc := by
    intro he
    have hv := congrArg Fin.val he
    simp at hv
  rw [tunnel,br_sum]
  have h (v : W) :
      bracket (c v • (hop o (j.succ,v) (j.castSucc,v) + hop o (j.castSucc,v) (j.succ,v)))
          (create o (j.castSucc,w)) =
        if v = w then c w • create o (j.succ,w) else 0 := by
    rw [bracket,Matrix.smul_mul,Matrix.mul_smul,← smul_sub,← bracket,br_add,bracket,bracket,
      hop_bracket o ho,hop_bracket o ho]
    by_cases hw : v = w <;> simp [he,hw]
  simp only [h,sum_ite_eq',mem_univ,ite_true]

theorem across (ho : Function.Injective o) (hU : ∀ j, Inside o (localRow j) (U j))
    (c : W → ℝ) (h : short o k X) : short o (k+1) (bracket (slab o c U) X) := by
  rw [slab,br_add,br_sum,br_sum]
  exact (short.sum fun j _ => (h.row ho (hU j)).weaken).add
    (short.sum fun j _ => h.step ho (support _ _ _))

theorem front (ho : Function.Injective o) (hU : ∀ j, Inside o (localRow j) (U j))
    (c : W → ℝ) (j : Fin d) (w : W) :
    ∃ X, short o (j.val+1) X ∧
      bracket (slab o c U) (create o (j.castSucc,w)) = c w • create o (j.succ,w) + X := by
  have hx : short o (j.val+1) (create o (j.castSucc,w)) := short.up ho (by simp) _
  have hi (i : Fin d) (hne : i ≠ j) :
      short o (j.val+1) (bracket (tunnel o c i) (create o (j.castSucc,w))) := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h|h
    · refine hx.near ho (support _ _ _) ?_
      intro u hu
      rcases hu with he|he <;> rw [he] <;> simp only [Fin.val_succ,Fin.val_castSucc] <;> omega
    · have hp : ∀ u : Row d W, bridge i u → j.val+1 ≤ u.1.val := by
        intro u hu
        rcases hu with he|he <;> rw [he] <;> simp only [Fin.val_succ,Fin.val_castSucc] <;> omega
      rw [hx.away (support _ _ _) hp]
      exact short.zero
  rw [slab,br_add,br_sum,br_sum,← add_sum_erase _ _ (mem_univ j),kick ho]
  refine ⟨_,(short.sum (s := univ) fun a _ => hx.row ho (hU a)).add
    (short.sum (s := univ.erase j) fun a ha => hi a (mem_erase.mp ha).1),?_⟩
  abel

end Mirror
end Plaquette
