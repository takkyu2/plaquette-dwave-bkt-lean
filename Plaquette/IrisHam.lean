module

public import Plaquette.IrisConj
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-! Invariance of onsite potentials, unoriented internal bonds and oriented external bonds. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Iris
open Matrix
set_option synthInstance.maxSize 4096
variable {n r m q : ℕ}

variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
variable (p : P ≃ P)

variable (G : Cell P I E)

def Fixed : Prop :=
  (∀ j, G.potential (p j) = G.potential j) ∧
  (∀ n, ∀ x : Site n, (∑ i, both (move x x (act p (G.inner i)))) =
    ∑ i, both (move x x (G.inner i))) ∧
  (∃ σ : E ≃ E, ∀ a e, act p (G.outer a e) = G.outer a (σ e))

theorem links {f : I → Link P} (σ : I ≃ I)
    (he : ∀ i, act p (f i) = f (σ i) ∨ act p (f i) = rev (f (σ i))) (x : Site n) :
    (∑ i, both (move x x (act p (f i)))) = ∑ i, both (move x x (f i)) := by
  rw [← Equiv.sum_comp σ (fun i => both (move x x (f i)))]
  refine sum_congr rfl fun i _ => ?_
  rcases he i with h|h
  · rw [h]
  rw [h,move_rev]

omit [Fintype E] in
theorem onsite_eq (h : Fixed p G) (x : Site n) :
    induced p n (onsite G x) = onsite G x := by
  unfold onsite
  simp only [map_add,map_sum,both_act,move_act,h.2.1]
  congr 1
  rw [← Equiv.sum_comp p (fun j => siteTerm G.U (G.potential j) x j)]
  simp only [siteTerm,map_add,map_smul,map_mul,count,h.1]

theorem external_eq (h : Fixed p G) (e : Bond n) :
    induced p n (transfer G e) = transfer G e := by
  obtain ⟨σ,he⟩ := h.2.2
  simp only [transfer,map_sum,move_act,he]
  exact Equiv.sum_comp σ (fun i => move e.1 (tip e) (G.outer e.2 i))

theorem hamiltonian (h : Fixed p G) (n : ℕ) :
    induced p n (H G n) = H G n := by
  simp only [H,map_add,map_sum,both_act,onsite_eq p G h,external_eq p G h]

theorem character (v : Copy m → Fin 4 → P)
    (p : Bool → P ≃ P) (u : Bool → Copy m ≃ Copy m)
    (he : ∀ b i j, p b (v i j) = v (u b i) (action b j))
    (h : ∀ b, Fixed (p b) G) : Character G v := by
  intro b
  refine ⟨p b,u b,he b,?_⟩
  intro n
  exact ⟨induced (p b) n,Signed.injective (Wedge.change (onMode (p b) n) order order),
    tr _,up _,hamiltonian _ _ (h b) _,onPair _ (he b),onMean _ (he b)⟩

end Iris
end Plaquette
