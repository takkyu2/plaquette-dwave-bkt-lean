module

public import Plaquette.CableScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Subtract the even Gaussian on complete rows. The resulting real activities recover the raw electronic coefficients and factor on separated supports. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Cable
open Beads Harmonic Veil Filter Topology Seed.Coat Coarse.Choices
variable {n N m : ℕ} {a b x ε δ K : ℝ} {j k : ℤ}
  {F H : Errors n} {A B D : Part n} {u v : Current n}

open Polymer
def slice (F : Errors n) (u : Current n) (A : Part n) : ℂ := F A (cut A u)

def coat (a : ℝ) (F : Errors n) (A : Part n) (u : Current n) :=
  ∑ D ∈ A.powerset, (-1:ℝ)^(A.card-D.card) *
    (F D (cut D u) * ∏ e ∈ A \ D, pairBase a (u e))

theorem coat_eq (a : ℝ) (F : Errors n) (A : Part n) (u : Current n) :
    (coat a F A u:ℂ) =
    correction (fun e => ↑(pairBase a (u e))) (slice F u) A := by
  simp [coat,correction,mob,Beads.pad,slice]

theorem cut_sub (h : D ⊆ A) (u : Current n) : cut D (cut A u) = cut D u := by
  funext e
  by_cases he : e ∈ D <;> simp [cut,he]
  simp [h he]

theorem coat_cut (a : ℝ) (F : Errors n) (A : Part n) (u : Current n) :
    coat a F A (cut A u) = coat a F A u := by
  refine sum_congr rfl fun D hd => ?_
  rw [cut_sub (mem_powerset.mp hd)]
  rw [show ∏ e ∈ A \ D, pairBase a (cut A u e) = ∏ e ∈ A \ D, pairBase a (u e) from
    prod_congr rfl fun e he => by simp [cut,(mem_sdiff.mp he).1]]

theorem coat_recover (a : ℝ) (F : Errors n) (u : Current n) :
    reference a (coat a F) u = F univ u := by
  apply Complex.ofReal_inj.mp
  have hh := recover (fun e => ↑(pairBase a (u e))) (slice F u) univ
  simp only [reference,red,coat_cut,Complex.ofReal_sum,Complex.ofReal_mul,coat_eq,
    Complex.ofReal_prod,← compl_eq_univ_sdiff] at *
  simpa [slice,show cut univ u = u by funext; simp [cut]] using hh

theorem slice_mul (h : Inputs F) (u : Current n) (ha : Apart (near n) A B) :
    slice F u (A∪B) = slice F u A * slice F u B := by
  have he : cut (A∪B) u = cut A u + cut B u := by
    have hh := cut_union ha.disjoint (cut_on (A∪B) u)
    rw [cut_sub subset_union_left,cut_sub subset_union_right] at hh
    exact hh.symm
  unfold slice
  rw [he,h.2 _ _ ha _ _ (cut_on A u) (cut_on B u),Complex.ofReal_mul]

theorem coat_input (a : ℝ) (hF : Inputs F) : Inputs (coat a F) := by
  have he (A : Part n) (u v : Current n) (h : cut A u = cut A v) :
      coat a F A u = coat a F A v := by rw [← coat_cut _ _ A u,h,coat_cut]
  refine ⟨by simp [coat,show cut (∅:Part n) 0 = 0 by funext; simp [cut],hF.1],?_⟩
  intro A B ha u v hu hv
  have hh := cut_pair ha.disjoint hu hv
  rw [← he A (u+v) u (hh.1.trans hu.cut.symm),← he B (u+v) v (hh.2.trans hv.cut.symm)]
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_mul,coat_eq,coat_eq,coat_eq]
  exact factor ha.disjoint (fun _ hx _ hy => slice_mul hF _ (ha.sub hx hy))

end Cable
end Plaquette
