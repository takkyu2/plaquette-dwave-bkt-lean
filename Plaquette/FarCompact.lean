module

public import Plaquette.FarTheorem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Subsequential compactness and independence from the diagonal convention at infinity. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
namespace Far
open Surface Plaquette.Lattice Time Layer Filter Topology
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {n d : ℕ}

variable {D : ℕ → ℕ} {K : ∀ i, Grid n (D i) → Grid n (D i) → ℝ}
variable {G : Space n → Space n → ℝ} {P : ℝ → ℝ} {p : ℝ}

def Sub (V : ℕ → Space n → Space n → ℝ) (φ : ℕ → ℕ) (G : Space n → Space n → ℝ) :=
  ∀ x y, Tendsto (fun i => V (φ i) x y) atTop (𝓝 (G x y))

def Long (V : ℕ → Space n → Space n → ℝ) (p : ℝ) :=
  (∃ φ G, StrictMono φ ∧ Sub V φ G) ∧
    ∀ φ G, StrictMono φ → Sub V φ G →
      ∃ q, p ≤ q ∧ q ≤ 1 ∧ ∀ a, Tendsto (G a) cofinite (𝓝 q)

def lifted (K : ∀ i, Grid n (D i) → Grid n (D i) → ℝ) (i : ℕ) (x y : Space n) :=
  K i (embed (D i) x) (embed (D i) y)

theorem compact (V : ℕ → Space n → Space n → ℝ)
    (h : ∀ᶠ i in atTop, ∀ x y, |V i x y| ≤ 1) :
    ∃ φ G, StrictMono φ ∧ Sub V φ G := by
  let W (i : ℕ) (u : Space n × Space n) := V i u.1 u.2
  let B : Set (Space n × Space n → ℝ) := {v | ∀ u, v u ∈ Set.Icc (-1:ℝ) 1}
  have hc : IsCompact B := isCompact_pi_infinite fun _ => isCompact_Icc
  have ht : ∀ᶠ i in atTop, W i ∈ B :=
    h.mono fun _ hh _ => abs_le.mp (hh _ _)
  obtain ⟨g,_,φ,hφ,hl⟩ := hc.tendsto_subseq' ht.frequently
  exact ⟨φ,fun x y => g (x,y),hφ,fun x y => (tendsto_pi_nhds.mp hl) (x,y)⟩

theorem reset_cluster (hd : Tendsto D atTop atTop) (hl : cluster K G) :
    cluster (D:=D) (fun i => reset (K i)) (reset G) := by
  intro x y
  by_cases he : x = y
  · subst y; simp only [reset,ite_true];exact tendsto_const_nhds
  rw [reset,ite_eq_right he]
  apply (hl x y).congr'
  filter_upwards [hd.eventually (eventually_ne he)] with i hi
  rw [reset,ite_eq_right hi]

theorem long (hp : 0 ≤ p) (hd : Tendsto D atTop atTop)
    (hk : ∀ᶠ i in atTop, Controlled (reset (K i)) P p)
    (hu : ∀ᶠ i in atTop, ∀ x y, |K i x y| ≤ 1) :
    Long (lifted K) p := by
  refine ⟨compact _ (hu.mono fun _ h _ _ => h _ _),?_⟩
  intro φ G hφ hc
  have hd' := hd.comp hφ.tendsto_atTop
  have hl : cluster (D:=D ∘ φ) (fun i => K (φ i)) G := hc
  obtain ⟨q,hq,hr,hh⟩ := pointwise hp hd' (P:=P) (hφ.tendsto_atTop.eventually hk)
    (reset_cluster hd' hl)
  refine ⟨q,hq,hr,fun a => (hh a).congr' ?_⟩
  have hf : ∀ᶠ y in cofinite, a ≠ y := by
    rw [eventually_cofinite];simp
  exact hf.mono fun y hy => ite_eq_right hy

end Far
end Crystal
end Plaquette
