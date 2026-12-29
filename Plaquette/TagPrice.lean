module

public import Plaquette.BlockBudget
public import Plaquette.SameStamp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! A bound of two for each charged electron label, also on the reflected side. -/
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

variable {α : Type} [Nonempty κ]


variable {N M : ℕ} {H : Sq κ}

def TagPrice (H : Sq κ) (F : Clock N → Sq κ) :=
  ∃ a : Clock N → ℝ, ((reel N).map a).sum = 2 ∧ ∀ u, Estimate H 0 (a u) (F u)

omit [Nonempty κ] in
theorem TagPrice.sign {F : Clock N → Sq κ} (h : TagPrice H F) {r : ℝ} (hr : r*r = 1) :
    TagPrice H (fun u => r • F u) := by
  obtain ⟨a,ha,hf⟩ := h
  refine ⟨a,ha,fun u => ?_⟩
  have he : |r| = 1 := by rw [← Real.sqrt_sq_eq_abs,sq,hr,Real.sqrt_one]
  simpa only [he,one_mul] using (hf u).smul r

theorem tag_trace {F : ι → Clock N → Sq κ} (hH : H.IsSymm) (o : ι → ℕ)
    {β : ℝ} (hβ : 80*N ≤ β) (hf : ∀ i, TagPrice H (F i)) :
    |(jets (thermal H β) o F (reel N) univ).trace| ≤ 2 ^ Fintype.card ι * partition H β := by
  unfold TagPrice at hf
  choose a ha hb using hf
  exact label_trace hH o hβ hb ha

variable {I J : Type} [Fintype I] [Fintype J]
  {e : ι ⊕ ι ≃ κ} {r : Signs ι} {p : Bool → I → J}
  {σ : I → Fin M → Local.Orb → ι} {τ : J → Fin M → Local.Orb → κ}

omit [Nonempty κ] [Fintype J] in
theorem tag_code (A : Op κ) (hc : ∀ y t, calibrated (pinpoint (τ y t)))
    (i : Index J M N) (q : Bool) : TagPrice A (code τ i q) := by
  refine ⟨fun u => if u = some i.2.2.1 then 2 else 0,?_,?_⟩
  · rw [reel,List.map_cons,List.sum_cons,List.map_ofFn,List.sum_ofFn]
    simp
  · intro u
    simp only [code,track]
    split
    · exact Estimate.insert A (hc _ _ _ _ q)
    · exact Estimate.zero A 0

omit [Nonempty κ] in
theorem Mount.tag (h : Mount e r p σ τ) (A : Op κ) (hc : ∀ y t, calibrated (pinpoint (τ y t)))
    (b : Bool) (i : Index I M N) (q : Bool) :
    TagPrice A (fun u => (port e r).push (onSide (parity ι) b (code σ i) q u)) := by
  obtain ⟨m,hm,he⟩ := h.track_code b i
  have ht := (tag_code A hc (swing p b i) q).sign hm
  simp only [he,smul_smul,hm,one_smul] at ht
  exact ht

end Surface
end Plaquette
