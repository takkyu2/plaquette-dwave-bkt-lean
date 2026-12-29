module

public import Plaquette.MolHaloCover
public import Plaquette.MolRingAligned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Match the grand and canonical equilibrium widths for a fixed seven-site molecule. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Result
open Filter Topology
set_option synthInstance.maxSize 4096

open Mol.Track Molecule Mol.Cellar Mol.Cellar.Wire
open scoped Seven
variable {r m : ℕ} {c : ℝ} {P : Tuning} {B : Provision c r m} {σ : ℝ}
open Mol.Cellar.Wire.Vapor
open Track (Label)

def MolecularApplicable (P : Tuning) (c : ℝ) (r m : ℕ) :=
  ∀ ρ : ℝ, 0.90 ≤ ρ → ρ ≤ 1.10 → ∀ j : ℕ → ℕ, Tendsto (loading7 r m j) atTop (𝓝 ρ) →
    Aligned (Tide.neutral P r m c) (corner r) (fun n => some (j n)) P.β c

theorem fitted_molecule (h : Window P B σ) {s : ℝ} (hs : s ∈ fieldRange) :
    let K₀ := P.β * (c*P.g^2 * ((Mol.rates P.l).J * (σ^2-s^2)))
    0 < K₀ ∧ K₀ = Tide.theory (vary P σ s) c := by
  intro K₀
  have hx := Tide.in_range hs
  have hw := Rain.shifted h hx
  have he : K₀ = Tide.theory (vary P σ s) c := by
    have hr := (setting h.ok.setting hx).circle
    have hr' : (vary P σ s).r^2 = σ^2-s^2 := by linarith
    rw [Tide.theory,Mol.Track.strength,hr']
    rfl
  have hp : 0 < Tide.theory (vary P σ s) c := by
    rw [Tide.theory,← hw.factor]
    exact mul_pos (by norm_num) (sq_pos_of_pos hw.rate.pos)
  exact ⟨he.symm ▸ hp,he⟩

theorem reservoir_molecule (h : Window P B σ) (hg : P.g ≤ Hydro.cap (Label m))
    (ht : Tide.Thick c r m) (ha : MolecularApplicable P c r m) :
    MolecularReservoir r m c P.U P.d P.l.μ P.l.t P.l.α (Mol.rates P.l).J
      (Mol.rates P.l).v P.g P.β := by
  obtain ⟨V,hv⟩ := Tide.full_profile h
  have he := Tide.law h hv hg ht
  have hu := h.ok.setting
  let G := fun s => hub (vary P σ s) r m c
  choose! K hK hK' hS hF using fun s (hs : s ∈ fieldRange) => Tide.common h hv hg ht hs
  have hm (s : ℝ) (hs : s ∈ fieldRange) :
      Macroscopic (G s) (corner r) (fun _ => none) P.β c (K s) :=
    at_response h.cell_count h.e (hK s hs) (molecule_aligned (Rain.shifted h (Tide.in_range hs))) (hS s hs)
  have hU : UniformPhase G (corner r) P.β K fieldRange :=
    uniform_phase h.cell_count h.e isCompact_Icc hm (fun _ hs => Tide.moving_stiffness h hs)
      (fun _ hs i j _ _ he => Tide.evolving_pair h hs i j he)
  have hC : 1344000 ≤ c := by linarith only [h.enough]
  have hen := envelope h.e hC hU (Tide.sweep h) hm
  obtain ⟨W,hW⟩ := by_density (B:=Set.Icc 0.90 1.10) isCompact_Icc he.continuous
    (fun _ hδ => he.exactField _ hδ.1 hδ.2) hU hen
  refine ⟨Tide.grandDensity P V,K,σ,hu.left,hu.right,hu.fixed,he.physical,he.strict,
    he.continuous,he.exactField,hU,W,hW,?_⟩
  intro s hs
  obtain ⟨hp,hq⟩ := fitted_molecule h hs
  have hf := hK' s hs
  rw [← hq] at hf
  refine ⟨he.error s hs,hp,hK s hs,hf,hm s hs,?_⟩
  intro hl hu' j hj
  have hx := at_response h.cell_count h.e (hK s hs) (ha _ hl hu' j hj)
  change Tendsto (Tide.filling r m j) _ _ at hj
  have hd : Tendsto (fun n => Tide.density n r m (j n)) atTop (𝓝 (Tide.grandDensity P V s)) :=
    hj.congr fun n => by rw [Tide.filling,Tide.density,Tide.sites_eq]
  obtain ⟨θ,hθ,hj'⟩ := Tide.pinned_path h hv hs hg ht hd rfl hl hu'
  exact ⟨hx (hF s hs hl hu' j hd),hW.share hs (Tide.local_pairing h hs hθ hj')⟩

end Result
end Plaquette
