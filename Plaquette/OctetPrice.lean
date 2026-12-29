module

public import Plaquette.OctetLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! Bound the two-pair squared norm by 256 times the electronic partition function in the limit. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open Plaquette.Lattice Plaquette.Lattice.Time
open NormedSpace Filter Topology


variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι] [Fintype ι]

variable {α : Type}


namespace Octet
variable {N M : ℕ} {H : Op κ} {β : ℝ}
    {I J : Type} [Fintype I] [Fintype J]
    {e : ι ⊕ ι ≃ κ} {r : Signs ι} {p : Bool → I → J}
    {σ : I → Fin M → Local.Orb → ι} {τ : J → Fin M → Local.Orb → κ}

theorem price (h : Mount e r p σ τ) (hc : ∀ y t, calibrated (pinpoint (τ y t)))
    (i j : Index I M N) (k : Eight) :
    TagPrice H (fun u => (port e r).push
      (doubled (parity ι) (four (code σ i) (code σ j)) k u)) := by
  obtain ⟨b,k⟩ := k
  rw [labels]
  fin_cases k
  · exact h.tag H hc b i false
  · exact h.tag H hc b i true
  · exact h.tag H hc b j false
  · exact h.tag H hc b j true

variable {C : Type} [Fintype C] [DecidableEq C] {a : Slice C (Fock ι) (Clock N)}

omit [DecidableEq C] in
theorem cost (h : Mount e r p σ τ) (hc : ∀ y t, calibrated (pinpoint (τ y t)))
    (hh : ∀ u, thermal H β u = (port e r).push (a.rate u)) (hH : H.IsSymm)
    (hβ : 80*N ≤ β) (i j : Index I M N) :
    |(jets a.rate rank (doubled (parity ι) (four (code σ i) (code σ j))) (reel N) univ).trace|
      ≤ 256 * partition H β := by
  let F := doubled (parity ι) (four (code σ i) (code σ j))
  let G := fun k u => (port e r).push (F k u)
  have he := route_jets (port e r).push (fun _ => 1) (F := F) (G := G) rank hh
    (fun _ _ => (one_smul _ _).symm) (reel N)
  have ht := tag_trace (F := G) hH rank hβ (price h hc i j)
  rw [← he,route_eq,prod_const_one,one_smul,(port e r).traceR] at ht
  norm_num [Eight] at ht
  exact ht

theorem eventual (h : Mount e r p σ τ) (hc : ∀ y t, calibrated (pinpoint (τ y t)))
    (hh : ∀ u, thermal H β u = (port e r).push (a.rate u)) (hH : H.IsSymm)
    (hβ : 80*N ≤ β) (hg : Graded a (parity ι)) (i j : Index I M N) :
    ∀ᶠ k in atTop, Phase.size (a.doubleV (reel N) (code σ i) (code σ j) k) ≤ 260 * partition H β := by
  have hu := (le_abs_self _).trans (cost h hc hh hH hβ i j)
  have hl := limit hg (code_odd σ i) (code_odd σ j) (reel N)
  exact (hl.eventually (gt_mem_nhds (hu.trans_lt
    (mul_lt_mul_of_pos_right (by norm_num : (256:ℝ) < 260) (positive hH _))))).mono fun _ ht => le_of_lt ht

end Octet

end Surface
end Plaquette
