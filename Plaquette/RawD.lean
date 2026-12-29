module

public import Plaquette.MatchD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Pointwise comparison, including the diagonal convention. The
constant multiplying the spin pair is the local overlap squared twice. -/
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


def raw (i : I) := (G.site i).plusD (G.odd i)

theorem raw_low (i : I) :
    (G.site i).P * G.raw i * (G.site i).P = m0 center • (G.east i + G.north i) :=
  (G.site i).plusD_low _

theorem raw_disjoint {i j : I} (he : i ≠ j) : Commute (G.site i).P (G.raw j) :=
  (G.outside he).left sieve_even _

theorem skew_disjoint {i j : I} (he : i ≠ j) : Commute (G.east i) (G.north j) :=
  ((G.outside he).left rx_even ry).smul_left _

def weightD : ℝ := 2*(m0 center)^2

theorem weight_range : 0.235 < weightD ∧ weightD < 0.236 := by
  unfold weightD
  constructor <;> nlinarith only [tuneM.1,tuneM.2]

variable [Fintype I] [Nonempty κ] {g β : ℝ}

theorem off_diagonal (hc : G.Cold (G.avg g β) (200000*g)) (hg : 0 ≤ g)
    {i j : I} (he : i ≠ j) :
    |G.avg g β (G.raw i * (G.raw j)ᵀ) - weightD * G.avg g β (G.east i * G.east j)| ≤
      800000*g := by
  have hv := G.law g β
  have hr (k : I) : Real.sqrt (G.avg g β (1-(G.site k).P)) ≤ 200000*g :=
    (Real.sqrt_le_sqrt (hc k)).trans_eq (Real.sqrt_sq (by positivity))
  have hh : Commute (G.site i).P (G.raw j)ᵀ := by
    have ht := commute_tr (G.raw_disjoint he)
    rwa [(G.site i).P_proj.symm.eq] at ht
  have hn : ‖(G.raw j)ᵀ‖ ≤ 1 := (norm_tr _).le.trans ((G.site j).plusD_cap _)
  have ht := hv.two_ends (G.site i).P_proj (G.site j).P_proj
    (show ‖G.raw i‖ ≤ 1 from (G.site i).plusD_cap _) hn (G.raw_disjoint he.symm) hh
    ((G.outside he.symm).left sieve_even sieve) (hr i) (hr j)
  have hl : (G.site j).P * (G.raw j)ᵀ * (G.site j).P = (m0 center • (G.east j + G.north j))ᵀ := by
    rw [← G.raw_low,transpose_mul,transpose_mul,(G.site j).P_proj.symm.eq,Matrix.mul_assoc]
  have hx (i : I) : (G.east i)ᵀ = G.east i := (G.site i).x_tr _
  have hy (i : I) : (G.north i)ᵀ = -G.north i := (G.site i).y_tr
  rw [G.raw_low,hl,hv.mixed_D (hx i) (hy i) (hx j) (hy j) (G.skew_disjoint he)
    (G.skew_disjoint he.symm) (G.equal_east g β i j)] at ht
  exact ht.trans_eq (by ring)

theorem completed (hc : G.Cold (G.avg g β) (200000*g)) (hg : 0 ≤ g)
    (hi : g ≤ 10^(-18:ℤ)) (i j : I) :
    weightD * G.avg g β (G.east i * G.east j) -
      (0.000001 + if i = j then 0.059 else 0) ≤ G.avg g β (G.raw i * (G.raw j)ᵀ) := by
  by_cases he : i = j
  · subst j
    have hv := G.law g β
    have hp := hv.square (G.raw i)ᵀ
    rw [transpose_transpose] at hp
    rw [ite_eq_left rfl,east,Rep.x_x,map_smul,smul_eq_mul]
    linarith only [hp,mul_le_mul_of_nonneg_left (hv.proj_le (G.site i).P_proj).1
      (show 0 ≤ weightD by linarith only [weight_range.1]),weight_range.2]
  · rw [ite_eq_right he]
    norm_num at hi
    linarith only [(abs_le.mp (G.off_diagonal hc hg he)).1,hi]

end Net
end Lattice
end Plaquette
