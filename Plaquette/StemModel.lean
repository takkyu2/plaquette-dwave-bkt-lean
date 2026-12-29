module

public import Plaquette.StemTube
public import Plaquette.JadeTime
public import Plaquette.MolJadeTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The unperturbed coefficients meet the marked pressure assumptions for either microscopic model. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Stem
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D L i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {F H : Errors n} {A B S T : Part n} {u v j : Current n}

variable {p q : Mark n} {P Q : Group n}

theorem near_self (ha : Big a) : Fog.Near a b b := by
  intro j
  rw [sub_self,abs_zero]
  exact Cable.toll_nn (Cable.reserve_pos ha).le _

end Stem
namespace Track
open Cellar Wire Square Beads Harmonic Crown Seed.Coat
set_option synthInstance.maxSize 4096
variable {n r m q c : ℕ} {σ a : ℝ} {P : Tuning} {B : Provision c r m q} (h : Window P B σ)

theorem Window.path_ready (f : ℕ → Copy m) (hf : Fresh f P.p)
    (hn : Fog.Near (capacity c) a (width P c)) :
    Stem.Ready a (capacity c) (activity (n:=n) h.length B.population (fun _ => f) P) := by
  have hc : Cable.ChainFits (capacity c) (Fintype.card (Fin (r+1))) := by simpa using h.fits
  obtain ⟨ha,hb,_⟩ := width_range h.large h.ok.setting h.lambda h.lambda'
  exact ⟨activity_inputs h.length P _ _ _,time_even h.length B.population _,
    Primal.symmetric h.length B.population (physical n r m) P f,
    Fog.real_pin ha hb hc hn (h.active _ (fun _ => hf))⟩

end Track
namespace Mol.Track
open Plaquette.Track Plaquette.Mol.Cellar Plaquette.Mol.Cellar.Wire Beads Harmonic Crown Coarse.Choices
set_option synthInstance.maxSize 4096
variable {n r m : ℕ} {σ c : ℝ} {P : Tuning} {B : Provision c r m} (h : Window P B σ)

include h in
theorem Window.spare : 2*width P c ≤ capacity c := by
  have hd := (width_range h.large h.ok.setting).2.2
  have hu := (size_range h.ok.setting).2
  have hp : 4 ≤ capacity c := by
    have hv := h.large
    unfold capacity
    nlinarith [(show Big mega from le_rfl).two]
  have he : width P c ^ 2 ≤ capacity c := by
    rw [hd,capacity,mul_comm (1000:ℝ)]
    exact mul_le_mul_of_nonneg_left hu ((sq_nonneg _).trans h.large)
  nlinarith [sq_nonneg (capacity c-2),mul_nonneg (show 0 ≤ capacity c-4 by linarith)
    (show 0 ≤ capacity c by linarith)]

theorem Window.path_ready (f : ℕ → Copy m) (hf : Fresh f P.p) :
    Stem.Ready (width P c) (capacity c) (activity (n:=n) h.length (fun _ => f) P) := by
  have hc : Cable.ChainFits (capacity c) (Fintype.card (Fin (r+1))) := by simpa using h.fits
  obtain ⟨ha,hb,_⟩ := width_range h.large h.ok.setting
  exact ⟨activity_inputs h.length P _ _ _,time_even h.length _,
    Primal.symmetric h.length (physical n r m) P f,
    Fog.real_pin ha hb hc (Stem.near_self (ha.trans hb)) (h.active _ (fun _ => hf))⟩

end Mol.Track
end Plaquette
