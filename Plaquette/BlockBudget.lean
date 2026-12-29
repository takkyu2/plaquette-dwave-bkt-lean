module

public import Plaquette.LabelBudget
public import Plaquette.FoldWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! A time-ordered trace costs the product of the individual label integrals. -/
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


variable {H : Sq κ} {p q : ι → ℝ} {t w : ℝ} {Y : Table κ ι}

theorem Envelope.block (h : Envelope H t p Y) (hp : ∀ i, 0 ≤ p i) (o : ι → ℕ)
    {F : ι → Sq κ} (hf : ∀ i, Estimate H 0 (q i) (F i)) (hw : 0 ≤ w) :
    Envelope H (w+t) (fun i => p i+q i) (integrate (driving ((-w) • H) o F) Y) := by
  intro s
  refine Estimate.closed (c := fun _ => (∏ i ∈ s, (p i+q i))) ?_ tendsto_const_nhds
    ((snap_limit _ _ _ _).apply_nhds s)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have ht := h.nsteps hp o hf hw (show 0 ≤ dt n by unfold dt; positivity) n s
  simpa only [dt,← mul_assoc,mul_inv_cancel₀ (by positivity : (n:ℝ) ≠ 0),one_mul] using ht

omit [Fintype ι] in
theorem origin_bound (H : Sq κ) :
    Envelope H 0 (fun _ : ι => 0) (origin κ ι) := by
  intro s
  rw [origin]
  by_cases he : s = ∅
  · rw [ite_eq_left he,he,prod_empty,← heat_zero H]
    exact Estimate.free H le_rfl
  · rw [ite_eq_right he]
    exact (Estimate.zero H _).mono (prod_nonneg fun _ _ => le_rfl)

variable {N : ℕ} {β : ℝ} {F : ι → Clock N → Sq κ} {a : ι → Clock N → ℝ}

theorem jets_cost (H : Sq κ) (o : ι → ℕ) (hβ : 80*N ≤ β)
    (hf : ∀ i u, Estimate H 0 (a i u) (F i u)) (l : List (Clock N)) :
    Envelope H (l.map (width β)).sum (fun i => (l.map (a i)).sum) (jets (thermal H β) o F l) := by
  induction l with
  | nil => simpa only [jets,List.map_nil,List.sum_nil] using (origin_bound (ι := ι) H)
  | cons u l ih =>
    have hp (i : ι) : 0 ≤ (l.map (a i)).sum := by
      refine List.sum_nonneg fun t ht => ?_
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
      exact (hf i j).nonneg
    have ht := ih.block hp o (fun i => hf i u) (width_pos hβ u)
    simp only [List.map_cons,List.sum_cons,jets]
    simpa only [add_comm (a _ u)] using! ht

theorem label_trace (hH : H.IsSymm) (o : ι → ℕ) (hβ : 80*N ≤ β)
    (hf : ∀ i u, Estimate H 0 (a i u) (F i u)) (ha : ∀ i, ((reel N).map (a i)).sum = 2) :
    |(jets (thermal H β) o F (reel N) univ).trace| ≤
      2 ^ Fintype.card ι * partition H β := by
  have ht := (jets_cost _ o hβ hf (reel N) univ).trace hH
  simpa only [ha,prod_const,card_univ,time_span] using ht

end Surface
end Plaquette
