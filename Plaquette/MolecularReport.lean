module

public import Plaquette.LaceReport
public import Plaquette.PhaseReport
public import Plaquette.MolWakeResult
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! The same pair-correlation and response statements on the seven-site molecular graph. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Result
open Filter Topology
set_option synthInstance.maxSize 4096

theorem molecular_electrons : Molecular := by
  unfold Molecular
  filter_upwards [Molecule.molecular_phases,eventually_ge_atTop (1344000:ℝ),
    eventually_ge_atTop (Coarse.Choices.mega^2)] with c hc hC hbig
  filter_upwards [hc,eventually_ge_atTop 2] with r hr hr'
  filter_upwards [hr,Mol.Track.provisions hbig r] with m hm hB
  obtain ⟨B⟩ := hB
  obtain ⟨hc',_,_,g₀,b,hg₀,hb,hb',h⟩ := hm
  refine ⟨hc',min g₀ B.cutoff,min b (Mol.Seam.hotScale r m),lt_min hg₀ B.positive,
    lt_min hb (Mol.Seam.hot_pos ..),lt_of_le_of_lt (min_le_left ..) hb',?_⟩
  intro U d μ t α hp ν g hν hg ht β hβ
  obtain ⟨l,rfl,rfl,rfl,rfl,rfl,ht',hh⟩ := h U d μ t α hp
  obtain ⟨ht,hcut⟩ := le_min_iff.mp ht
  obtain ⟨hL,hH⟩ := hh ν g (hν.trans ht') hg ht β hβ
  refine ⟨?_,?_⟩
  case refine_2 =>
    intro hz
    obtain ⟨hx,hy⟩ := le_min_iff.mp hz
    have hf := B.grand_flat hr' l (hν.trans ht') hg hcut hβ hy
    exact normal_of (Eventually.of_forall (hH hx).1) (hH hx).2.2 hf
  intro hx hy
  obtain ⟨_,_,_,_,_,_,⟨_,hmin,hmax,hu',hv',ha⟩,hlim,hlocal⟩ := hL hx hy
  constructor
  · apply ordered_of
    filter_upwards [ha (1/1000) (by norm_num) le_rfl] with n hn
    obtain ⟨hr',K,_,_,_,_,_,_,_,ha'⟩ := hn
    refine ⟨(fun _ h => by cases h),fun i => calibrate hc' g (le_trans (by norm_num) hu')
      (le_trans hv' (by norm_num)) (hr'.1 i),?_⟩
    intro x y hxy
    exact ⟨fun i j => ((ha' x y hxy).1 i j).2,(ha' x y hxy).2.2⟩
  apply aligned_of hC hβ hlim hlocal
  intro τ hτ hτ'
  filter_upwards [ha τ hτ (by linarith only [hτ'])] with n hn
  obtain ⟨_,K,hk,hk',_,_,_,hs,hf,hv⟩ := hn
  have hp : 0 < K := lt_of_lt_of_le (by linarith only [hC]) hk
  refine ⟨K,readout hC hk hk' hmin hmax
    (fun i => thin hp hτ (hs.1 i)) ?_,(fun _ h => by cases h),
    fun f h => (hf f h).trans (by linarith)⟩
  intro x y hxy
  obtain ⟨h₃,h₄⟩ := hv x y hxy
  exact ⟨fun i j => normalized_of (h₃ i j).1,normalized_of h₄.1⟩

end Result
end Plaquette
