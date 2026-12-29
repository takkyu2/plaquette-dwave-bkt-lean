module

public import Plaquette.LoamMany
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Bounds on inverses of scalar partition sums on a fixed number of labels. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test Matrix
open Height hiding flat
namespace Loam

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
  {s h b r M N ε δ t : ℝ} {I : Flow n} {φ ψ : Face n} {U : Test.Z n}
  {T : Tagged n → ℂ} {D : Background n} {G : Batch n} {v : State n}

variable {α : Type} {A B E : Finset α} {H : Contact α} {w u : α → ℂ} {K : ℕ}


def Stable (H : Contact α) (w : α → ℂ) (E : Finset α) :=
  ∀ A ⊆ E, gas H w A ≠ 0 ∧ ‖(gas H w A)⁻¹‖ ≤ Real.exp (A.card:ℝ)

theorem stable [DecidableEq α] {f : α → ℝ} (h : Sparse H f E)
    (hu : ∀ x ∈ E, ‖u x‖ ≤ f x) : Stable H u E := by
  intro A ha
  have hp := h.quot hu ha ha
  rw [quotGas,sdiff_self,Finset.bot_eq_empty,gas_empty,one_div] at hp
  refine ⟨h.nonzero hu ha,hp.trans (Real.exp_le_exp.mpr ?_)⟩
  have hm := sum_le_sum (s:=A) fun i hi => h.point (ha hi)
  rw [sum_const,nsmul_eq_mul] at hm
  linarith only [hm,Nat.cast_nonneg (α:=ℝ) A.card]

theorem weaker {f : α → Prop} (hs : Stable (thin H f) u E)
    (hu : ∀ x ∈ E, ¬f x → u x = 0) : Stable H u E := by
  intro A ha
  rw [thin_gas hu ha]
  exact hs A ha

theorem Dual.inverse {a b : ℂ} (u : Dual ε a b M) (he : 0 ≤ ε)
    (ha : a ≠ 0) (hb : b ≠ 0) (ha' : ‖a⁻¹‖ ≤ N) (hb' : ‖b⁻¹‖ ≤ N) :
    Dual ε a⁻¹ b⁻¹ (N+N*M*N) := by
  have h := (norm_nonneg _).trans ha'
  have hm := u.nonneg
  have hu : N ≤ N+N*M*N := le_add_of_nonneg_right (by positivity)
  refine ⟨ha'.trans hu,hb'.trans hu,?_⟩
  rw [show a⁻¹-b⁻¹ = a⁻¹*(b-a)*b⁻¹ by field_simp,norm_mul,norm_mul,norm_sub_rev b]
  refine (mul_le_mul (mul_le_mul ha' u.gap (norm_nonneg _) h) hb'
    (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_add ε N]
  linarith only [mul_nonneg he h]

theorem Dual.zero (he : 0 ≤ ε) (hm : 0 ≤ M) : Dual ε 0 0 M :=
  Dual.same he (by rwa [norm_zero])

def price (K : ℕ) (M : ℝ) := 2^K * (2*M)^K

theorem gas_control (ha : A ⊆ E) (hk : E.card ≤ K) (he : 0 ≤ ε) (hm : 1 ≤ M)
    (hu : ∀ x ∈ E, Dual ε (u x) (w x) M) (H : Contact α) :
    Dual ε (gas H u A) (gas H w A) (price K M) := by
  have hp : 1 ≤ 2*M := by linarith
  have hn := zero_le_one.trans hp
  have hv := (card_le_card ha).trans hk
  unfold gas
  refine (Dual.sum (M:=(2*M)^K) ?_).mono he ?_
  · intro B hb
    have hh := mem_powerset.mp hb
    unfold term
    split
    · exact (Dual.prod he fun _ hx => hu _ (ha (hh hx))).mono he
        (pow_le_pow_right₀ hp ((card_le_card hh).trans hv))
    exact .zero he (by positivity)
  unfold price
  rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hv) (by positivity)

end Loam
end Coarse
end Plaquette
