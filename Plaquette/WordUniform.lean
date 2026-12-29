module

public import Plaquette.WordPerm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Transfer alphabet symmetries to the full batch and separately to its higher-degree part. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seed
open scoped Classical
open Matrix Finset Test Polymer Coarse
open Height hiding flat
variable {n j k : ℕ} {X Y : Label n} {o x y : Site n} {s h b p q r : ℝ}
    {I J : Flow n} {ψ φ : Face n} {m : Site n → ℤ}

variable {α : Type} {A B E : Finset α} {H : Contact α}
    {L : α → Label n} {W : α → Word n} {c u : α → ℂ} {D : Coarse.Background n}
    {d : α → ℝ}
variable {z : ℝ} {e : α → ℕ} {C : Finset (Finset α)} {f : α → ℝ} {t : ℕ}

open Coarse.Choices Coarse.Background
variable {a : ℝ}

variable {π₀ : Picture n} {σ : Equiv.Perm α}


namespace Rename
variable (g : Rename s H L E W c e π₀ σ)
include g

theorem all : π₀.Carries 0 (feed s 0 0 H L E W c) := by
  intro X _
  have ht := g.graph_move.pack (ℓ:=π₀.label) (L:=region L)
    (τ:=π₀.send) (f:=block s 0 0 H W c)
    (D:=E) (fun _ ha => g.entry ha) (fun _ _ => g.sets _) X
  rw [g.allowed] at ht
  exact ht

theorem remaining : σ.finsetCongr.finsetCongr (rest L E e) = rest L E e := by
  have hv : σ.finsetCongr.finsetCongr (bunch L E) = bunch L E := by
    rw [bunch,← g.graph_move.zones,g.allowed]
  ext A
  obtain ⟨B,rfl⟩ := σ.finsetCongr.surjective A
  have hi : σ.finsetCongr B ∈ bunch L E ↔ B ∈ bunch L E :=
    (congrArg (fun U => σ.finsetCongr B ∈ U) hv.symm).to_iff.trans (pass_mem ..)
  rw [pass_mem,rest,mem_filter,mem_filter,hi,pass_sum]
  exact and_congr_right fun hb => by rw [sum_congr (s₁:=B) rfl
    (fun i hi => g.rank i ((mem_zones.mp hb).1 hi))]

theorem higher : π₀.Carries 0 (second s H L E W c e) := by
  intro X _
  rw [second,press,press,sum_filter,sum_filter]
  conv_lhs => rw [← g.remaining,pass_sum]
  rw [map_sum]
  refine sum_congr rfl fun A ha => ?_
  simp only [g.sets,π₀.label.injective.eq_iff,
    g.entry (mem_zones.mp (mem_filter.mp ha).1).1,apply_ite π₀.send,map_zero]

end Rename

def Symmetries (s : ℝ) (H : Contact α) (L : α → Label n) (E : Finset α)
    (W : α → Word n) (c : α → ℂ) (e : α → ℕ) :=
  let p (π₀ : Picture n) := ∃ σ, Rename s H L E W c e π₀ σ
  (∀ o, p (frameOnly (relocate o))) ∧ p (frameOnly (exchange n)) ∧
    p (frameOnly (reverseX n)) ∧ p (reverseAll n) ∧ p (conjugate n)

theorem Symmetries.both (g : Symmetries s H L E W c e) :
    Uniform 0 (feed s 0 0 H L E W c) ∧ Uniform 0 (second s H L E W c e) := by
  obtain ⟨ht,⟨_,h₁⟩,⟨_,h₂⟩,⟨_,h₃⟩,⟨_,h₄⟩⟩ := g
  exact ⟨⟨fun o => (ht o).choose_spec.all,h₁.all,h₂.all,h₃.all,h₄.all⟩,
    ⟨fun o => (ht o).choose_spec.higher,h₁.higher,h₂.higher,h₃.higher,h₄.higher⟩⟩

end Seed
end Plaquette
