module

public import Plaquette.JoinMark
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! A slot with tags on both sides acts linearly on the parity-corrected weights of the suffix. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker


variable {C α : Type} [Fintype C] [DecidableEq C]

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι]


structure Slot (κ ι : Type) where
  base : Sq κ
  L : ι → Sq κ
  R : ι → Sq κ
  LR : ι → ι → Sq κ

abbrev PairTable (κ ι : Type) := Fock ι → Fock ι → Sq κ

def Slot.apply (T : Slot κ ι) (o : ι → ℕ) (X : PairTable κ ι) (s t : Fock ι) :=
  T.base * X s t + ((∑ i ∈ s, signAt o i s • (T.L i * X (s.erase i) t)) +
    (∑ j ∈ t, signAt o j t • (((-1:ℝ)^s.card) • (T.R j * X s (t.erase j)))) +
    ∑ i ∈ s, ∑ j ∈ t, signAt o i s • (signAt o j t • (((-1:ℝ)^(s.erase i).card) •
        (T.LR i j * X (s.erase i) (t.erase j)))))

omit [DecidableEq κ] in
theorem Slot.apply_sum (T : Slot κ ι) (o : ι → ℕ) {δ : Type} (u : Finset δ) (X : δ → PairTable κ ι)
    (s t : Fock ι) :
    ∑ j ∈ u, T.apply o (X j) s t =
    T.apply o (fun a b => ∑ j ∈ u, X j a b) s t := by
  simp only [Slot.apply,sum_add_distrib,Finset.mul_sum,Finset.smul_sum]
  congr 1
  congr 1
  · congr 1 <;> rw [sum_comm]
  · rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm

variable (a : Slice C κ α) (P : Sq κ) (o : ι → ℕ) (A B : ι → α → Sq κ)
    (u : α) (X Y : Fock ι → Sq κ) (s t : Fock ι)

def Slice.slot : Slot (κ × κ) ι where
  base := a.bulk u
  L i := (A i u * P) ⊗ₖ a.stay u
  R j := (a.stay u * P) ⊗ₖ B j u
  LR i j := A i u ⊗ₖ B j u

def joined : PairTable (κ × κ) ι :=
  fun s t => screw P s t (X s ⊗ₖ Y t)

theorem paired_step (hp : P*P = 1) {r : ℝ} (hr : r*r = 1)
    (hx : ∀ p, Grade P (X p) (r * (-1)^p.card)) :
    ∑ c, joined P (a.addSlot o A u c r X) (a.addSlot o B u c r Y) s t =
      (a.slot P A B u).apply o (joined P X Y) s t := by
  simp only [joined,← screw_sum,Slice.addSlot,Slice.pair_steps a u r hr,screw_add]
  rw [screw_left,allL P s t o A u _ hx,allR P s t o B u _ (hx _),allBoth P s t o A B u hp]
  rfl

def Slice.kernel (l : List α) : PairTable (κ × κ) ι :=
  fun s t => ∑ h, joined P (a.history o A l h) (a.history o B l h) s t

theorem Slice.kernel_cons (hg : Graded a P) (hx : ∀ i u, Grade P (A i u) (-1)) (l : List α) :
    a.kernel P o A B (u::l) = (a.slot P A B u).apply o (a.kernel P o A B l) := by
  funext s t
  unfold kernel
  change ∑ h : Fock C × Paths C l, joined P (a.history o A (u::l) h)
      (a.history o B (u::l) h) s t = _
  rw [Fintype.sum_prod_type,sum_comm]
  have he := Slot.apply_sum (a.slot P A B u) o univ
    (fun h => joined P (a.history o A l h) (a.history o B l h)) s t
  refine Eq.trans ?_ he
  refine sum_congr rfl fun h _ => ?_
  simp only [history_cons]
  exact paired_step a P o A B u (a.history o A l h) (a.history o B l h) s t
    hg.square (stamp_sq l h) (hg.hist o A hx l h)

end Surface
end Plaquette
