module

public import Plaquette.ProbeCalc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Spin sums, restrictions to the ends of an edge and their
commutation relations with local projectors. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


namespace Net
variable {κ I E : Type} [Fintype κ] [DecidableEq κ] [DecidableEq I]
    [Fintype E] (G : Net κ I E)


def pole (s : Finset I) := ∑ i ∈ s, G.east i

theorem pole_tr (s : Finset I) : (G.pole s)ᵀ = G.pole s := by
  simp only [pole,east,transpose_sum,Rep.x_tr]

theorem pole_norm (s : Finset I) : ‖G.pole s‖ ≤ s.card * (1/2:ℝ) := by
  rw [pole]
  refine (norm_sum_le _ _).trans ?_
  simpa only [sum_const,nsmul_eq_mul,east] using
    sum_le_sum (s := s) (fun i _ => (G.site i).x_norm (G.odd i))

theorem on_pole (s : Finset I) : G.On s (G.pole s) := by
  intro i hi B
  exact Commute.sum_right _ _ _ fun j hj =>
    G.on_east j i (fun h => hi (mem_singleton.mp h ▸ hj)) B

theorem east_P (i : I) : G.east i * (G.site i).P = G.east i := by
  rw [east,Rep.x,Rep.P,Matrix.smul_mul,← map_mul,rx_r]

theorem P_east (i : I) : (G.site i).P * G.east i = G.east i := by
  rw [east,Rep.x,Rep.P,Matrix.mul_smul,← map_mul,rx_l]

theorem square_pole (i : I) (s : Finset I) : Commute (G.site i).P (G.pole s) := by
  apply Commute.sum_right
  intro j _
  by_cases h : i = j
  · subst j; exact (G.P_east i).trans (G.east_P i).symm
  · exact G.on_east j i (by simpa using h) _

theorem pair_pole (e : E) (s : Finset I) : Commute (G.P e) (G.pole s) :=
  (G.square_pole (G.left e) s).mul_left (G.square_pole (G.right e) s)

theorem initial_pole [Fintype I] (s : Finset I) : Commute G.initial (G.pole s) := by
  apply Commute.sum_left
  intro i _
  apply Commute.sum_right
  intro j _
  by_cases h : i = j
  · subst j
    have he : (G.site i).H * G.east i = 0 := by
      rw [← G.P_east i,← Matrix.mul_assoc,Rep.HP,zero_mul]
    have ht : G.east i * (G.site i).H = 0 := by
      rw [← G.east_P i,Matrix.mul_assoc,Rep.PH,mul_zero]
    exact he.trans ht.symm
  · exact G.on_east j i (by simpa using h) _

variable {G} {t : Finset I} {B : Sq κ}

theorem On.local_pole (hb : G.On t B) (s : Finset I) :
    lie B (G.pole s) = lie B (G.pole (s ∩ t)) := by
  rw [pole,pole,lie_last,lie_last]
  apply Eq.symm
  apply sum_subset inter_subset_left
  intro i hi h
  exact lie_eq_zero (((hb i (fun he => h (mem_inter.mpr ⟨hi,he⟩)) rx).smul_left _).symm)

theorem On.pole_local (hb : G.On t B) (s : Finset I) :
    lie (G.pole s) B = lie (G.pole (s ∩ t)) B := by
  rw [lie_flip,hb.local_pole,lie_flip B,neg_neg]

theorem On.inner_pole (hb : G.On t B) (s : Finset I) :
    G.On t (lie B (G.pole s)) := by
  rw [hb.local_pole]
  have hx := (G.on_pole (s ∩ t)).weaken inter_subset_right
  exact (hb.mul hx).minus (hx.mul hb)

theorem On.outer_pole (hb : G.On t B) (s : Finset I) :
    G.On t (lie (G.pole s) B) := by
  rw [hb.pole_local]
  have hx := (G.on_pole (s ∩ t)).weaken inter_subset_right
  exact (hx.mul hb).minus (hb.mul hx)

variable (G)

theorem shade_norm (s : Finset I) (e : E) : ‖G.pole (s ∩ G.ends e)‖ ≤ 1 := by
  have ht : ((s ∩ G.ends e).card:ℝ) ≤ 2 := by
    exact_mod_cast (card_le_card inter_subset_right).trans_eq (G.ends_card e)
  exact (G.pole_norm _).trans (by linarith only [ht])

theorem shade_X (s : Finset I) (e : E) : G.pole (s ∩ G.ends e) * G.X e = 0 := by
  rw [pole,Matrix.sum_mul]
  apply sum_eq_zero
  intro i hi
  rw [← G.east_P i,Matrix.mul_assoc,G.from_end (mem_inter.mp hi).2,mul_zero]

end Net
end Lattice
end Plaquette
