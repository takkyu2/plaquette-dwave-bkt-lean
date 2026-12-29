module

public import Plaquette.MolRingCommon
public import Plaquette.MolBarResult
public import Plaquette.MolRingStatement
public import Plaquette.RingMacroscopic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! A common physical plane law at the selected molecular density. -/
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

theorem molecule_aligned (h : Window P B σ) :
    Aligned (hub P r m c) (corner r) (fun _ => none) P.β c := by
  have hC : 1344000 ≤ (c:ℝ) := by linarith [h.great]
  obtain ⟨_,hmin,hmax,_,_,ha'⟩ := h.measured
  apply aligned_of hC h.e h.stiffness_limit h.resolved
  intro τ hτ hτ'
  filter_upwards [ha' τ hτ (by linarith only [hτ'])] with n hn
  obtain ⟨_,K,hk,hk',_,_,_,hs,hf,hv⟩ := hn
  have hp : 0 < K := lt_of_lt_of_le (by linarith only [hC]) hk
  refine ⟨K,readout hC hk hk' hmin hmax
    (fun i => thin hp hτ (hs.1 i)) ?_,(fun _ h => by cases h),
    fun f h => (hf f h).trans (by linarith)⟩
  intro x y hxy
  obtain ⟨h₃,h₄⟩ := hv x y hxy
  exact ⟨fun i j => normalized_of (h₃ i j).1,normalized_of h₄.1⟩

theorem molecule_fixed {l : Mol.Levels} {g β ρ : ℝ} {j : ℕ → ℕ}
    (hC : 1344000 ≤ c) (hβ : 0 < β) (hρ : 0.90 ≤ ρ) (hρ' : ρ ≤ 1.10)
    (hj : Tendsto (loading7 r m j) atTop (𝓝 ρ)) (hl : Tide.MolecularCold c r m l g β) :
    let G := model r m l.U l.d l.μ l.t l.α g c 0
    OrderedPlane G (corner r) (fun n => some (j n)) β g c (1/520) ∧
    Aligned G (corner r) (fun n => some (j n)) β c := by
  intro G
  have hc : 0 < c := by linarith
  constructor
  · apply ordered_of
    have he := (hl.1.2.2.2.2 ρ hρ hρ' j hj).1
    filter_upwards [he] with n h
    refine ⟨h.1,fun i => ⟨(h.2.1 i).1,(h.2.1 i).2.trans ?_⟩,fun x y hxy => h.2.2 x y hxy (Nat.zero_le _)⟩
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  apply aligned_of hC hβ (hl.2.2 ρ hρ hρ' j hj).1 (hl.2.2 ρ hρ hρ' j hj).2
  intro t ht' ht''
  have he := Tide.band (r:=r) (m:=m) (j:=j) hρ hρ' hj
  filter_upwards [he,hl.2.1 t ht' ht''] with n hn hp
  obtain ⟨γ,w,s,_,_,hmin,hmax,_,_,K,hk,hk',_,hs,hf,hv⟩ := hp _ hn
  refine ⟨K,readout hC hk hk' hmin hmax
    (fun i => (hs i).2) ?_,Bank.charge_ok hn.ok,hf⟩
  intro x y hxy
  obtain ⟨h₃,h₄⟩ := hv x y hxy (Tide.reached r m n x y hxy (Nat.zero_le _))
  exact ⟨fun i j => (h₃ i j).1,h₄.1⟩

end Result
end Plaquette
