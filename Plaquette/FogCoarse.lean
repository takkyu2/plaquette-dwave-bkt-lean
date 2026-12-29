module

public import Plaquette.FogReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A crude holomorphic bound per coarse edge, uniform in the electric currents. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Fog
open Harmonic Beads Veil Filter Topology Seed.Coat Coarse.Choices
variable {n N m : ℕ} {a b x ε δ K r R M : ℝ} {j k : ℤ}
  {F H : Errors n} {A B D : Seed.Coat.Part n} {u v : Current n}
  {I : Type} [Fintype I] [DecidableEq I]
open Cable

theorem add {f g : ℝ → ℂ} (hf : Air.Box R M f) (hg : Air.Box R K g) :
    Air.Box R (M+K) (fun t => f t + g t) := by
  obtain ⟨F,hf,hb⟩ := hf
  obtain ⟨G,hg,ha⟩ := hg
  exact ⟨fun z => F z + G z,⟨hf.1.add hg.1,fun t ht => by
    dsimp only;rw [hf.2 _ ht,hg.2 _ ht]⟩,fun z hz =>
      (norm_add_le ..).trans (add_le_add (hb z hz) (ha z hz))⟩

theorem sum {α : Type} {s : Finset α} {f : α → ℝ → ℂ} {C : α → ℝ}
    (h : ∀ i ∈ s, Air.Box R (C i) (f i)) :
    Air.Box R (∑ i ∈ s, C i) (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Air.Box.const (R:=R) 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact add (h i (mem_insert_self ..)) (ih (fun _ hx => h _ (mem_insert_of_mem hx)))

omit [DecidableEq I] in
theorem chain_charge [Nonempty I] (hm : 0 ≤ M) (A : Seed.Coat.Part n) (j : Current n) :
    (∏ e ∈ strip I A, toll M (spread I j e)) ≤
    (M^(Fintype.card I))^A.card * decay A j := by
  have hh := Fintype.card_pos (α:=I)
  simp only [strip,toll,spread,prod_mul_distrib,prod_const,card_product,card_univ,
    prod_product,decay,Nat.mul_comm A.card,pow_mul]
  exact mul_le_mul_of_nonneg_left (Polymer.prod_cost (fun _ _ => by positivity)
    (fun e _ => pow_le_of_le_one (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (by have := abs_nonneg (j e:ℝ);linarith)) (by omega))) (by positivity)

end Fog
end Plaquette
