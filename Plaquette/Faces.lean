module

public import Plaquette.Bend
public import Plaquette.Arrival
public import Plaquette.Twist
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Opposite faces. The near cut carries the whole twist, with half the
pair angle for a single electron. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
open scoped Kronecker ComplexConjugate Matrix.Norms.Operator
namespace Plaquette
namespace Mirror
open Tensor

variable {ι : Type}

def link (A : Sq ι) (g k : ℝ) := g • wave A k + g • wave Aᵀ (-k)

theorem link_cone {g : ℝ} (hg : 0 ≤ g) (A : Sq ι) (k : ℝ) : Waves ι (link A g k) :=
  ((Waves.base _ _).scale hg).add ((Waves.base _ _).scale hg)

theorem phase_star (k x : ℝ) : star (phase k x) = phase (-k) x := by
  simp [phase,← Complex.exp_conj]

theorem wave_star (A : Sq ι) (k x : ℝ) :
    (wave A k x)ᴴ = wave Aᵀ (-k) x := by
  rw [wave,wave,conjTranspose_smul,liftR_star,phase_star,← kroneckerMap_transpose]

theorem link_star (A : Sq ι) (g k x : ℝ) : (link A g k x)ᴴ = link A g k x := by
  simp only [link,Pi.add_apply,Pi.smul_apply,conjTranspose_add,conjTranspose_smul,
    star_trivial,wave_star,transpose_transpose,neg_neg,add_comm]

theorem twin_star [DecidableEq ι] {A : Sq ι} (ha : A.IsSymm) (x : ℝ) :
    (twin A x)ᴴ = twin A x := by
  rw [twin,liftR_star,transpose_add,← kroneckerMap_transpose,← kroneckerMap_transpose,
    ha.eq,transpose_one]

theorem read_pos [Fintype ι] [DecidableEq ι] [Nonempty ι] {A : Sq ι} {B : Field ι}
    (ha : A.IsSymm) (β x : ℝ) (hb : (B x)ᴴ = B x) : 0 < read (run A B β) x := by
  have hs : (dbl (β • (twin A x + B x))).IsSymm := by
    rw [IsSymm,dbl_star,conjTranspose_smul,star_trivial,conjTranspose_add,twin_star ha,hb]
  have hp := exp_trace_pos hs
  rw [← dbl_exp,dbl_trace] at hp
  exact pos_of_mul_pos_right hp (by norm_num)

variable {W : Type} {d : ℕ} [Fintype W] [DecidableEq W]
  {o : Row d W → ℕ} {U : Fin (d+1) → Op (Row d W)} {g β x : ℝ}

def face (o : Row d W → ℕ) (g k : ℝ) (j : Fin (d+1)) :=
  ∑ w : W, link (create o (j,w)) g k

def cut (o : Row d W → ℕ) (g : ℝ) := face o g (1/2) 0 + face o g 0 (Fin.last d)

theorem face_cone (o : Row d W → ℕ) (hg : 0 ≤ g) (k : ℝ) (j : Fin (d+1)) :
    Waves _ (face o g k j) := Waves.sum _ fun _ _ => link_cone hg _ _

theorem cut_cone (o : Row d W → ℕ) (hg : 0 ≤ g) : Waves _ (cut o g) :=
  (face_cone o hg _ _).add (face_cone o hg _ _)

theorem cut_star (o : Row d W → ℕ) (g x : ℝ) : (cut o g x)ᴴ = cut o g x := by
  simp only [cut,face,Pi.add_apply,Finset.sum_apply,conjTranspose_add,conjTranspose_sum,
    link_star]

theorem near (o : Row d W → ℕ) (hg : 0 < g) (w : W) :
    Contains (cut o g) (wave (create o (0,w)) (1/2)) :=
  (Contains.sum (fun _ _ => link_cone hg.le _ _) (mem_univ w)
    ((Contains.scale hg _).left ((Waves.base _ _).scale hg.le))).left (face_cone o hg.le _ _)

theorem far (o : Row d W → ℕ) (hg : 0 < g) (w : W) :
    Contains (cut o g) (wave (create o (Fin.last d,w))ᵀ 0) := by
  have he : Contains (face o g 0 (Fin.last d)) (wave (create o (Fin.last d,w))ᵀ (-0)) :=
    Contains.sum (fun _ _ => link_cone hg.le _ _) (mem_univ w)
      ((Contains.scale hg _).right ((Waves.base _ _).scale hg.le))
  rw [neg_zero] at he
  exact he.right (face_cone o hg.le _ _)

variable [Nonempty W] {c : W → ℝ}

theorem drop_angle (ho : Function.Injective o) (hU : ∀ j, Inside o (localRow j) (U j))
    (ha : (slab o c U).IsSymm) (hc : ∀ w, c w ≠ 0)
    (hg : 0 < g) (hb : 0 < β) (hx : Real.cos (x/2) ≠ 1) :
    0 < defect (run (slab o c U) (cut o g) β) x := by
  let w : W := Classical.arbitrary _
  exact transmission ha (cut_cone o hg.le) (near o hg w) (far o hg w) hb
    (by rwa [add_zero,one_div,inv_mul_eq_div]) (pow_ne_zero d (hc w)) (reach ho hU c w)

theorem strict (ho : Function.Injective o) (hU : ∀ j, Inside o (localRow j) (U j))
    (ha : (slab o c U).IsSymm) (hc : ∀ w, c w ≠ 0)
    (hg : 0 < g) (hb : 0 < β) :
    0 < bend (read (run (slab o c U) (cut o g) β)) β := by
  have he := cut_cone o hg.le
  have hp := fun x => read_pos ha β x (cut_star o g x)
  obtain ⟨hu,hv⟩ := smooth (slab o c U) he β
  have hx : 0 < 2 * Real.pi := by positivity
  have hd := drop_angle ho hU ha hc hg hb (x := 2 * Real.pi)
    (by rw [mul_div_cancel_left₀ _ (by norm_num),Real.cos_pi]; norm_num)
  have hl := bend_floor (kernel_exp _ he hb.le) hb hu hv hp hx
  exact pos_of_mul_pos_right (pos_of_mul_pos_left
    (lt_of_lt_of_le (mul_pos (by norm_num) hd) hl) (sq_nonneg _)) (mul_pos hb (hp 0)).le

end Mirror
end Plaquette
