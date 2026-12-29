module

public import Plaquette.LineLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr

/-! A Poincaré bound and the opposite bound on the top of the spectrum. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal
namespace Flow
set_option synthInstance.maxSize 4096


variable {d : ℕ}


def lineX (f : Profile d) (v w : Cycle d) :=
  ∑ u, (f ![u,v,w] - f ![u+1,v,w])^2

def lineY (f : Profile d) (u w : Cycle d) :=
  ∑ v, (f ![u,v,w] - f ![u,v+1,w])^2

def lineZ (f : Profile d) (u v : Cycle d) :=
  ∑ w, (f ![u,v,w] - f ![u,v,w+1])^2

theorem dir_lines (f : Profile d) :
    dir f f =
      (∑ v, ∑ w, lineX f v w) + (∑ u, ∑ w, lineY f u w) + ∑ u, ∑ v, lineZ f u v := by
  rw [dir,Fin.sum_univ_three,cube_sumX,cube_sumY,cube_sum]
  simp only [bondAt,shiftX,shiftY,shiftZ,lineX,lineY,lineZ,sq]

theorem chain_price (a b c e : ℝ) :
    (a-e)^2 ≤ 3*((a-b)^2 + (b-c)^2 + (c-e)^2) := by
  linarith only [sq_nonneg (a-b-(b-c)),sq_nonneg (b-c-(c-e)),sq_nonneg (a-b-(c-e))]

theorem pair_loss (f : Profile d) (x y : Cube d) :
    4*(f x - f y)^2 ≤ 3*length d * (lineX f (x 1) (x 2) +
      lineY f (y 0) (x 2) + lineZ f (y 0) (y 1)) := by
  obtain ⟨⟨u,v,w⟩,rfl⟩ := (triple d).surjective x
  obtain ⟨⟨i,j,k⟩,rfl⟩ := (triple d).surjective y
  change 4*(f ![u,v,w] - f ![i,j,k])^2 ≤ 3*length d *
    (lineX f v w + lineY f i w + lineZ f i j)
  have ha := cycle_difference (fun a => f ![a,v,w]) u i
  have hb := cycle_difference (fun b => f ![i,b,w]) v j
  have hc := cycle_difference (fun c => f ![i,j,c]) w k
  unfold lineX lineY lineZ
  linarith only [ha,hb,hc,chain_price (f ![u,v,w]) (f ![i,v,w]) (f ![i,j,w]) (f ![i,j,k])]

theorem count_lines (f : Profile d) :
    (∑ x : Cube d, ∑ y : Cube d,
      (lineX f (x 1) (x 2) + lineY f (y 0) (x 2) + lineZ f (y 0) (y 1))) =
      length d ^ 4 * dir f f := by
  have hy : (∑ w, ∑ i, lineY f i w) = (∑ i, ∑ w, lineY f i w) := sum_comm
  have hc : (Fintype.card (Cube d) : ℝ) = length d ^ 3 := count_cube d
  have h2 (i j k : Cycle d) : ![i,j,k] (2:Fin 3) = k := rfl
  rw [dir_lines]
  simp only [cube_sum,Finset.sum_add_distrib,Matrix.cons_val_zero,Matrix.cons_val_one,
    h2,hc,sum_const,nsmul_eq_mul,card_univ,length_card,← Finset.mul_sum]
  rw [hy]
  ring

theorem poincare {f : Profile d} (hz : ∑ x, f x = 0) :
    product f f ≤ (3/8)*length d ^ 2 * dir f f := by
  have he := sum_le_sum (s := univ) fun x _ =>
    sum_le_sum (s := univ) fun y _ => pair_loss f x y
  simp only [← Finset.mul_sum,variance_identity,hz,count_lines] at he
  have hp := length_pos d
  have ht : (Fintype.card (Cube d) : ℝ) = length d ^ 3 := count_cube d
  rw [ht] at he
  have hh : product f f = ∑ x, f x ^ 2 := by simp only [product,sq]
  rw [hh]
  apply le_of_mul_le_mul_left _ (show 0 < length d ^ 3 by positivity)
  linarith only [he]

theorem translate_sum {n : ℕ} (a : Fin n) (f : Grid n d → ℝ) :
    ∑ x, f (step a x) = ∑ x, f x := by
  let e : Grid n d := fun i => if i = a then 1 else 0
  refine Fintype.sum_equiv (Equiv.addRight e) _ _ (fun x => congrArg f ?_)
  change step a x = x + e
  funext i; by_cases h : i = a <;> simp [step,e,h]

theorem lap_top (f : Profile d) : dir f f ≤ 12 * product f f := by
  have hh (a : Fin 3) : (∑ x, bondAt f f x (step a x)) ≤ 4 * product f f := by
    have he (x : Cube d) :
        bondAt f f x (step a x) ≤ 2*(f x*f x) + 2*(f (step a x)*f (step a x)) := by
      unfold bondAt; linarith only [sq_nonneg (f x + f (step a x))]
    refine le_trans (sum_le_sum (s := univ) (fun x _ => he x)) ?_
    rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,translate_sum a (fun x => f x * f x)]
    unfold product; exact le_of_eq (by ring)
  rw [dir,Fin.sum_univ_three]
  linarith only [hh 0,hh 1,hh 2]

end Flow

end Crystal
end Plaquette
