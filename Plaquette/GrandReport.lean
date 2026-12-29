module

public import Plaquette.LaceReport
public import Plaquette.ChemicalReport
public import Plaquette.WakeResult
public import Plaquette.PanResult
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Grand canonical algebraic order and helicity modulus stated solely with electronic parameters. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Result
open Filter Topology
set_option synthInstance.maxSize 4096

theorem variable_electrons : Grand := by
  unfold Grand
  filter_upwards [Square.quantitative_bkt,eventually_ge_atTop (1344000:ℕ)] with c hc hbC
  have hc' : 0 < c := by omega
  have hC : (1344000:ℝ) ≤ c := by exact_mod_cast hbC
  filter_upwards [hc] with a ha
  filter_upwards [ha] with m hm
  obtain ⟨hs,g₀,b,hg₀,hb,hb',h⟩ := hm
  refine ⟨hc',hs,g₀,min b (Square.threshold (4*a+3) m ((a+1)*c)),hg₀,
    lt_min hb (Square.threshold_pos ..),lt_of_le_of_lt (min_le_left ..) hb',?_⟩
  intro U d hu hU hd hD
  obtain ⟨l,hl,hh⟩ := h U d hu hU hd hD
  refine ⟨l.X,l.Y,chemical_center hl,?_⟩
  intro g lam δ hg ht h₁ h₂ hδ
  obtain ⟨γ,hγ,he⟩ := detuning hl hδ g
  rw [← he]
  intro β hβ
  obtain ⟨hL,hH⟩ := hh g lam γ hg ht h₁ h₂ hγ β hβ
  refine ⟨?_,?_⟩
  case refine_2 =>
    intro hz
    obtain ⟨hx,hy⟩ := le_min_iff.mp hz
    have hl' : |lam| ≤ 11/10 := by rw [abs_of_nonneg (by linarith)]; exact h₂
    exact normal_of (Eventually.of_forall (hH hx).1) (hH hx).2 (Wake.open_flat hl hl' hγ hg.le hβ hy)
  intro hx hy
  obtain ⟨_,_,_,_,hmin,hmax,hu',hv',ha'⟩ := (hL hx hy).2.1
  constructor
  · apply ordered_of
    filter_upwards [ha' (1/1000) (by norm_num) le_rfl] with n hn
    obtain ⟨hr,K,_,_,_,_,_,_,hp⟩ := hn
    refine ⟨(fun _ h => by cases h),fun i => calibrate (Nat.cast_pos.mpr hc') g hu' hv' (hr.1 i),?_⟩
    intro x y hxy
    exact ⟨fun i j => ((hp x y hxy).1 i j).2,(hp x y hxy).2.2⟩
  apply aligned_of hC hβ (hL hx hy).2.2.1 (hL hx hy).2.2.2
  intro τ hτ hτ'
  filter_upwards [ha' τ hτ (by linarith only [hτ'])] with n hn
  obtain ⟨_,K,hk,hk',_,_,hs,hf,hv⟩ := hn
  have hp : 0 < K := lt_of_lt_of_le (by linarith only [hC]) hk
  refine ⟨K,readout hC hk hk' (lt_of_lt_of_le (by norm_num) hmin.le) hmax
    (fun i => thin hp hτ (hs.1 i)) ?_,(fun _ h => by cases h),
    fun f h => (hf f h).trans (by linarith)⟩
  intro x y hxy
  obtain ⟨h₃,h₄⟩ := hv x y hxy
  exact ⟨fun i j => normalized_of (h₃ i j).1,normalized_of h₄.1⟩

end Result
end Plaquette
