module

public import Plaquette.ElbowSeries
public import Plaquette.VaneWidth
import Mathlib.Tactic.Choose

/-! A continuous width and locally uniform pair and stiffness limits in the physical field. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Result
open Filter Topology
set_option synthInstance.maxSize 4096

def UniformPhase {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E] {m : ℕ}
    (G : ℝ → Cell P I E) (v : Copy m → Fin 4 → P) (β : ℝ) (K : ℝ → ℝ) (S : Set ℝ) :=
  ContinuousOn K S ∧
  (∀ b, TendstoUniformlyOn (fun n s => stiffness (G s) n none β b)
    (fun s => PairLimit.variance (K s) / β) atTop S) ∧
  ∀ x y : SpinWave.Point, x ≠ y → ∀ i, ∃ f : ℝ → ℝ, ContinuousOn f S ∧
    TendstoUniformlyOn (fun n s => values (G s) v (fun _ => none) β n i
      (SpinWave.place n x) (SpinWave.place n y)) f atTop S

open SpinWave PairLimit
variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E] {m : ℕ}
  {G : ℝ → Cell P I E} {v : Copy m → Fin 4 → P} {β c : ℝ} {K : ℝ → ℝ} {S : Set ℝ}

theorem field_pairs {x y : SpinWave.Point}
    (hp : ∀ s ∈ S, ∀ i j, ∃ z, ∀ θ : ℕ → ℝ, Tendsto θ atTop (𝓝 s) →
      Tendsto (fun n => samples (G (θ n)) v (fun _ => none) β x y i j n) atTop (𝓝 z))
    (hc : IsCompact S) (a : Option (Copy m × Copy m)) :
    ∃ f : ℝ → ℝ, ContinuousOn f S ∧ TendstoUniformlyOn
      (fun n s => values (G s) v (fun _ => none) β n a (place n x) (place n y)) f atTop S := by
  choose! z hz using hp
  let f := fun s => a.elim ((Fintype.card (Copy m):ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, z s i j)
    (fun p => z s p.1 p.2)
  have hf : Vane.Follows
      (fun n s => values (G s) v (fun _ => none) β n a (place n x) (place n y)) f S := by
    intro s hs θ hθ
    unfold f
    cases a with
    | some p => exact hz s hs p.1 p.2 θ hθ
    | none =>
      simp only [values,Option.elim_none,avgCorr_eq]
      exact (tendsto_finsetSum univ (fun i _ => tendsto_finsetSum univ (fun j _ =>
        hz s hs i j θ hθ))).const_mul _
  exact ⟨f,hf.continuous,hf.uniform hc⟩

theorem uniform_phase (hc : 0 < c) (hβ : 0 < β) (hS : IsCompact S)
    (hm : ∀ s ∈ S, Macroscopic (G s) v (fun _ => none) β c (K s))
    (hu : ∀ s ∈ S, ∃ z, ∀ i, ∀ θ : ℕ → ℝ, Tendsto θ atTop (𝓝 s) →
      Tendsto (fun n => stiffness (G (θ n)) n none β i) atTop (𝓝 z))
    (hp : ∀ s ∈ S, ∀ i j, ∀ {x y : SpinWave.Point}, x ≠ y →
      ∃ z, ∀ θ : ℕ → ℝ, Tendsto θ atTop (𝓝 s) →
        Tendsto (fun n => samples (G (θ n)) v (fun _ => none) β x y i j n) atTop (𝓝 z)) :
    UniformPhase G v β K S := by
  have hh (i : Bool) : Vane.Follows (fun n s => stiffness (G s) n none β i)
      (fun s => variance (K s)/β) S := by
    intro s hs θ hθ
    obtain ⟨z,hz⟩ := hu s hs
    have hv := (hm s hs).choose_spec.2.1.2.2.2.2.2 i
    have he : z = variance (K s)/β :=
      tendsto_nhds_unique (hz i (fun _ => s) tendsto_const_nhds) hv
    rw [he] at hz
    exact hz i θ hθ
  refine ⟨Vane.width hc hβ ?_ (hh false).continuous,fun i => (hh i).uniform hS,?_⟩
  · intro s hs
    have hz := (hm s hs).choose_spec.2.1
    exact ⟨hz.1,hz.2.1⟩
  exact fun x y hxy => field_pairs (fun s hs i j => hp s hs i j hxy) hS


end Result
end Plaquette
