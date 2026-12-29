module

public import Plaquette.LightEconomy
public import Plaquette.DimerSigns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Normalized sine and cosine modes give isotropic tests for the molecular double commutator. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
namespace Light
open Filter Topology Real

open scoped ComplexConjugate
set_option synthInstance.maxSize 4096
variable {n d : ℕ}

abbrev Mode (n d : ℕ) := Grid n d × Bool
def field (t : Mode n d) := wave t.1 t.2
def freq (t : Mode n d) := speed t.1
def pay (t : Mode n d) := weight (freq t) / vol n d
def diag (n d : ℕ) := (∑ k : Grid n d, weight (speed k)) / vol n d
def off (n d : ℕ) := (∑ k : Grid n d, weight (speed k)*speed k) / vol n d

theorem pay_nn (t : Mode n d) : 0 ≤ pay t :=
  div_nonneg (weight_nn (speed_bound t.1)) (vol_pos _ _).le

theorem field_bound (t : Mode n d) (x : Grid n d) : |field t x| ≤ 1 := wave_bound _ _ _

theorem pay_total : ∑ t : Mode n d, pay t = 2*diag n d := by
  simp only [Fintype.sum_prod_type,pay,freq,sum_const,card_univ,Fintype.card_bool,
    nsmul_eq_mul,Nat.cast_ofNat,← mul_sum,← sum_div,diag,mul_div_assoc]

theorem reaxis (a b : Fin n) (f : ℝ → ℝ) :
    (∑ k : Grid n d, f (speed k)*C (k a)) = ∑ k : Grid n d, f (speed k)*C (k b) := by
  let e := Equiv.swap a b
  let p : Equiv.Perm (Grid n d) :=
    ⟨fun k => k ∘ e,fun k => k ∘ e.symm,fun k => by ext; simp,fun k => by ext; simp⟩
  apply Fintype.sum_equiv p
  intro k
  have he : speed (p k) = speed k := by
    unfold speed
    rw [show (∑ i, C (p k i)) = ∑ i, C (k i) from Equiv.sum_comp e (fun i => C (k i))]
  rw [he,show p k b = k a by simp [p,e]]

variable [NeZero n]
theorem axis_sum (a : Fin n) (f : ℝ → ℝ) :
    (∑ k : Grid n d, f (speed k)*C (k a)) = ∑ k : Grid n d, f (speed k)*speed k := by
  have he : (∑ b : Fin n, ∑ k : Grid n d, f (speed k)*C (k a)) =
      ∑ b, ∑ k : Grid n d, f (speed k)*C (k b) := sum_congr rfl fun b _ => reaxis a b f
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_comm] at he
  apply mul_left_cancel₀ (show (n:ℝ) ≠ 0 by exact_mod_cast NeZero.ne n)
  rw [he,mul_sum]
  exact sum_congr rfl fun k _ => by rw [← mul_sum,speed_sum];ring

theorem isotropic (n d : ℕ) [NeZero n] : Mol.Dimer.Isotropic (n:=n) (d:=d) pay field (diag n d) (off n d) := by
  constructor
  · intro x
    simp only [Fintype.sum_prod_type,pay,freq,field,← mul_sum,wave_norm,mul_one,← sum_div,diag]
  intro a x
  simp only [Fintype.sum_prod_type,pay,freq,field,← mul_sum,wave_edge,div_mul_eq_mul_div,
    ← sum_div,off,axis_sum a weight]

theorem pay_bounds (hn : 2 ≤ n) (hu : n ≤ 3) (hd : 10^24 ≤ d) :
    diag n d + off n d ≤ 1.212 ∧ diag n d - off n d ≤ 0.450 := by
  obtain ⟨hp,hm⟩ := price_bounds hn hu hd
  simp only [plus,minus,mul_add,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib] at hp hm
  rw [diag,off,← add_div,← sub_div,div_le_iff₀ (vol_pos _ _),div_le_iff₀ (vol_pos _ _)]
  exact ⟨hp,hm⟩

theorem diag_bound (hn : 2 ≤ n) (hu : n ≤ 3) (hd : 10^24 ≤ d) : diag n d ≤ 0.831 := by
  obtain ⟨hp,hm⟩ := pay_bounds hn hu hd
  linarith only [hp,hm]

theorem weighted_cost {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (A : Mol.Dimer.ArrayData κ n d) (F : A.net.Transfer) {g β : ℝ}
    (hg : 0 < g) (hi : g ≤ 10^(-60:ℤ)) (hb : 0 < β)
    (hc : 1 ≤ β*g^2) (s : Commute (F.total g) A.net.tally)
    (hn : 2 ≤ n) (hu : n ≤ 3) (hd : 10^24 ≤ d) :
    (∑ t, pay t * A.moment F g β (field t)) ≤
      0.831*A.cost0 (F.avg g β) + 0.381*A.cost1 (F.avg g β) + 10^(-16:ℤ)*vol n d := by
  obtain ⟨hp,hm⟩ := pay_bounds hn hu hd
  apply A.majorize F hg hi hb hc s (isotropic n d) field_bound pay_nn _ hp hm
  rw [pay_total]
  linarith only [hp,hm]

end Light
end Crystal
end Plaquette
