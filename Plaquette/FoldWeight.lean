module

public import Plaquette.JoinScreen
public import Plaquette.Rim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! Spatial coefficients, the seam norm and the trace without sources. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open NormedSpace Filter Topology


variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι] [Fintype ι]


open Plaquette.Lattice Plaquette.Lattice.Time Local
variable {α : Type} [DecidableEq α]


variable {M N : ℕ} {I J : Type} [Fintype I] [Fintype J]

omit [Fintype I] in
theorem weigh_plus (f h : I → ℝ) :
    weigh (M := M) (N := N) (f+h) = weigh f + weigh h := by
  funext i; simp [weigh,add_mul]

omit [Fintype I] in
theorem weigh_minus (f h : I → ℝ) :
    weigh (M := M) (N := N) (f-h) = weigh f - weigh h := by
  funext i; simp [weigh,sub_mul]

theorem spread_seam {p : J → I} {h : I → ℝ} {w : J → ℝ} (hs : SameSum p h w) :
    SameSum (liftIndex (M := M) (N := N) p) (weigh h) (weigh w) := by
  intro F
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [weigh,liftIndex,mul_assoc,← Finset.mul_sum]
  exact hs _

theorem seam_norm (w : J → ℝ) (r : ℝ) :
    (∑ i : Index J M N, weigh w i ^ 2 * r^2) =
      4 * M * N * r^2 * (∑ j, w j ^ 2) := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,weigh,polarity,ite_true,Bool.false_eq_true,
    ite_false,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem blank_general (H : Sq κ) (β : ℝ) (l : List (Clock N)) :
    bareProduct (thermal H β) l = heat H (l.map (width β)).sum := by
  induction l with
  | nil => simp [bareProduct,heat_zero]
  | cons u l ih => rw [bareProduct,List.map_cons,List.sum_cons,heat_add,ih]; rfl

theorem time_span (β : ℝ) (N : ℕ) : ((reel N).map (width β)).sum = β := by
  rw [reel,List.map_cons,List.sum_cons,List.map_ofFn,List.sum_ofFn]
  simp [width,mul_comm]

theorem blank_thermal [Nonempty κ] (H : Sq κ) (β : ℝ) (N : ℕ) :
    Slice.blank (thermal H β) (reel N) = partition H β := by
  rw [blank_eq,blank_general,time_span,partition]

def gain (M N : ℕ) := 16 * (M:ℝ) * N * Plaquette.Lattice.strength
def chi (M N : ℕ) (g : ℝ) := 1 / (16 * (M:ℝ) * N * Plaquette.Lattice.strength^2 * (80*g)^2)

theorem gain_pos (hM : 0 < M) (hN : 0 < N) : 0 < gain M N := by
  have h := strength_pos
  unfold gain; positivity

theorem chi_pos (hM : 0 < M) (hN : 0 < N) {g : ℝ} (hg : 0 < g) : 0 < chi M N g := by
  have h := strength_pos
  unfold chi; positivity

def irForm (H : Op ι) (β : ℝ) (τ : I → Fin M → Orb → ι) (N : ℕ) (f : I → ℝ) :=
  physical H β τ N f / (partition H β * gain M N ^ 2)

theorem ir_zero (H : Op ι) (β : ℝ) (τ : I → Fin M → Orb → ι) (N : ℕ) :
    irForm H β τ N 0 = 0 := by simp [irForm,physical,unscaled,weigh]

theorem chi_cancel {g Z : ℝ} (hg : 0 < g) (hZ : 0 < Z) (hM : 0 < M) (hN : 0 < N)
    (A B C W : ℝ)
    (he : A ≤ (B+C)/2 + 4 * M * N * (2/(80*g))^2 * W * Z) :
    A / (Z * gain M N^2) ≤ (B / (Z * gain M N^2) + C / (Z * gain M N^2))/2 + chi M N g * W := by
  have hz := gain_pos hM hN
  refine le_trans (div_le_div_of_nonneg_right he (show 0 ≤ Z * gain M N^2 by positivity)) ?_
  apply le_of_eq
  have h := strength_pos
  unfold gain chi
  field_simp
  ring


end Surface
end Plaquette
