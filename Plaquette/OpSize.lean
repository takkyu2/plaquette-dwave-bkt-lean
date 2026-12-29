module

public import Plaquette.Quiet
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Local estimates use the Hilbert-space operator norm. Constants
are uniform in the size of the complement. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem norm_tr (X : Sq κ) : ‖Xᵀ‖ = ‖X‖ := by
  rw [← conjTranspose_eq_transpose_of_trivial,Matrix.l2_opNorm_conjTranspose]

theorem gram_norm (X : Sq κ) : ‖Xᵀ * X‖ = ‖X‖ ^ 2 := by
  rw [← conjTranspose_eq_transpose_of_trivial,Matrix.l2_opNorm_conjTranspose_mul_self,sq]

theorem short {A : Sq κ} (ha : Projection A) : ‖A‖ ≤ 1 := by
  have he := gram_norm A
  rw [ha.square] at he
  nlinarith

theorem product_le {A B : Sq κ} {a b : ℝ} (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
    ‖A*B‖ ≤ a*b := (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

theorem plus_cap {A B : Sq κ} {a b : ℝ} (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
    ‖A+B‖ ≤ a+b := (norm_add_le _ _).trans (add_le_add ha hb)

theorem minus_cap {A B : Sq κ} {a b : ℝ} (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
    ‖A-B‖ ≤ a+b := (norm_sub_le _ _).trans (add_le_add ha hb)

theorem sum_norm {ι : Type} [Fintype ι] {f : ι → Sq κ} {a : ℝ}
    (h : ∀ i, ‖f i‖ ≤ a) : ‖∑ i, f i‖ ≤ Fintype.card ι * a := by
  refine (norm_sum_le _ _).trans ?_
  simpa using sum_le_sum (s := univ) (fun i _ => h i)

theorem short_number (i : Orb) : Projection (number i) where
  symm := diagonal_transpose _
  idem := by
    rw [number,diagonal_mul_diagonal]
    congr 1; funext j; split <;> simp

theorem short_creation (E : Rep κ) (t : Bool) (i : Orb) :
    ‖E.atSite (act1 t i)‖ ≤ 1 := by
  have he := short (E.proj (short_number i).compl)
  rw [← vacancy Fin.val,map_mul,E.tr,gram_norm] at he
  have hu : ‖E.atSite (create Fin.val i)‖ ≤ 1 := by nlinarith
  cases t
  · exact hu
  · rw [act1,ite_eq_left rfl,E.tr,norm_tr]; exact hu

theorem unit_proj (a : Bool) : Projection (unit a a) where
  symm := unit_tr _ _
  idem := by rw [unit_mul,ite_eq_left rfl]

theorem short_unit (E : Rep κ) (a b : Bool) : ‖E.atSite (unit a b)‖ ≤ 1 := by
  have h := gram_norm (E.atSite (unit a b))
  rw [← E.tr,unit_tr,← map_mul,unit_mul,ite_eq_left rfl] at h
  nlinarith [short (E.proj (unit_proj b))]

theorem short_axes (L R : Rep κ) (v w : Labels) : ‖axes L R v w‖ ≤ 1 := by
  simpa [axes] using product_le (short_unit L v.1 w.1) (short_unit R v.2 w.2)

theorem short_beam (L R : Rep κ) (p q : Bool) : ‖beam L R p q‖ ≤ 16 := by
  have he (t u i) : ‖shaft L R i t u‖ ≤ 1 := by
    simpa [shaft] using product_le (short_creation L t i) (short_creation R u i)
  have ht := sum_norm (fun i => minus_cap (he (!p) q i) (he p (!q) i))
  exact ht.trans (by norm_num [Orb])

theorem green_len (p q : Bool) (v : Labels) :
    br (green exactSym (sent p q v)) (green exactSym (sent p q v)) ≤ 3600 := by
  let X := sent p q v
  have hp : br X X ≤ 8 := by
    rw [show X = _ from across_sign p q v,br_smul,smul_br]
    have ht : br (parallel v) (parallel v) ≤ 8 :=
      le_trans (le_add_of_nonneg_right (br_nonneg _)) (channels_total _).le
    have hh (u : ℝ) : polarity p * (polarity p * u) = u := by cases p <;> simp [polarity]
    rw [hh]
    split
    · exact ht
    · exact opposite_bound v
  have he : br (green exactSym X) (green exactSym X) ≤ 400 * br X X := by
    rw [parseval exactSym,parseval exactSym,Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro j _
    rw [fourier_green]
    rcases lt_or_ge (omega exactSym i j) (edgeGap+edgeGap) with hm|hm
    · simp [X,sent_band p q v i j hm]
    · unfold edgeGap at hm
      have ho : 0 < omega exactSym i j := by linarith
      rw [div_mul_div_comm,div_le_iff₀ (mul_pos ho ho)]
      linarith only [mul_nonneg (sq_nonneg (fourier exactSym X i j))
        (show 0 ≤ 400*(omega exactSym i j)^2-1 by nlinarith)]
  exact he.trans (by linarith)

theorem short_mixer {L R : Rep κ} (p q : Bool) (h : Apart L R) :
    ‖mixer L R p q‖ ≤ 240 := by
  have he (v : Labels) : ‖column L R v (green exactSym (sent p q v))‖ ≤ 60 := by
    let X := green exactSym (sent p q v)
    have hh := gram_norm (column L R v X)
    rw [column_gram _ _ h,norm_smul,Real.norm_eq_abs,abs_of_nonneg (br_nonneg _)] at hh
    have hl : br X X * ‖axes L R v v‖ ≤ 3600*1 :=
      mul_le_mul (green_len _ _ _) (short_axes _ _ _ _) (norm_nonneg _) (by norm_num)
    change ‖column L R v X‖ ≤ 60
    nlinarith
  have ht := sum_norm he
  exact ht.trans (by norm_num [Labels])

end Lattice
end Plaquette
