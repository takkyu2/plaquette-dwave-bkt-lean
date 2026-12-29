module

public import Plaquette.HaloCover
public import Plaquette.RingAligned
public import Plaquette.RingStatement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Use the pressure-derived density law and both responses at the same tilt. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Result
open Filter Topology
set_option synthInstance.maxSize 4096

open Track Square Cellar Cellar.Wire Cellar.Wire.Vapor
variable {c r m q : ℕ} {P : Tuning} {B : Provision c r m q} {σ : ℝ}

def Applicable (P : Tuning) (c r m q : ℕ) :=
  ∀ ρ : ℝ, 0.56 ≤ ρ → ρ ≤ 0.94 → ∀ j : ℕ → ℕ, Tendsto (loading r m j) atTop (𝓝 ρ) →
    Aligned (Tide.neutral P r m q) (corner r) (fun n => some (j n)) P.β c

theorem fitted (h : Window P B σ) {s : ℝ} (hs : s ∈ fieldRange) :
    let K₀ := P.β * ((c:ℝ)*P.g^2 * (P.lam^2 * Local.J P.l P.U P.d * (σ^2-s^2)))
    0 < K₀ ∧ K₀ = Tide.theory (vary P σ s) c := by
  intro K₀
  have hx := Tide.in_range hs
  have hw := Rain.shifted h hx
  have he : K₀ = Tide.theory (vary P σ s) c := by
    have hr := (setting h.ok.setting hx).circle
    have hr' : (vary P σ s).r^2 = σ^2-s^2 := by linarith
    rw [Tide.theory,Track.strength,hr']
    rfl
  have hp : 0 < Tide.theory (vary P σ s) c := by
    rw [Tide.theory,← hw.factor]
    exact mul_pos (by norm_num) (sq_pos_of_pos hw.rate.pos)
  exact ⟨he.symm ▸ hp,he⟩

theorem reservoir (h : Window P B σ) (hg : P.g ≤ Hydro.cap (Label m))
    (ht : Tide.Thick c r m q) (ha : Applicable P c r m q) :
    Reservoir r m q c P.U P.d P.l.X P.l.Y (Local.J P.l P.U P.d) (Local.anis P.l P.U P.d)
      (Local.bias P.l P.U P.d) P.g P.lam P.β := by
  obtain ⟨V,hv⟩ := Tide.full_profile h
  have he := Tide.law h hv hg ht
  have hu := h.ok.setting
  let G := fun s => hub (vary P σ s) r m q
  choose! K hK hK' hS hF using fun s (hs : s ∈ fieldRange) => Tide.common h hv hg ht hs
  have hm (s : ℝ) (hs : s ∈ fieldRange) :
      Macroscopic (G s) (corner r) (fun _ => none) P.β c (K s) :=
    at_response h.cell_count h.e (hK s hs) (window_aligned (Rain.shifted h (Tide.in_range hs))) (hS s hs)
  have hU : UniformPhase G (corner r) P.β K fieldRange :=
    uniform_phase h.cell_count h.e isCompact_Icc hm (fun _ hs => Tide.moving_stiffness h hs)
      (fun _ hs i j _ _ he => Tide.evolving_pair h hs i j he)
  have hC : 1344000 ≤ (c:ℝ) := by linarith only [h.enough]
  have hen := envelope h.e hC hU (Tide.sweep h) hm
  obtain ⟨W,hW⟩ := by_density (B:=Set.Icc 0.56 0.94) isCompact_Icc he.continuous
    (fun _ hδ => he.exactField _ hδ.1 hδ.2) hU hen
  refine ⟨Tide.grandDensity P V,K,σ,hu.left,hu.right,hu.fixed,he.physical,he.strict,
    he.continuous,he.exactField,hU,W,hW,?_⟩
  intro s hs
  obtain ⟨hp,hq⟩ := fitted h hs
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
