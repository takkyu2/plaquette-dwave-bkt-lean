module

public import Plaquette.LaceReport
public import Plaquette.PhaseReport
public import Plaquette.WakeResult
public import Plaquette.BarResult
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! No hypotheses about spectra, exchange parameters or density selection remain in the canonical theorem. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Result
open Filter Topology
set_option synthInstance.maxSize 4096

theorem fixed_electrons : Canonical := by
  unfold Canonical
  filter_upwards [Square.canonical_bkt,eventually_ge_atTop (1344000:ℕ)] with c hc hbC
  have hc' : 0 < c := by omega
  have hC : (1344000:ℝ) ≤ c := by exact_mod_cast hbC
  filter_upwards [hc] with a ha
  filter_upwards [ha] with m hm
  let r := 4*a+3
  let q := (a+1)*c
  obtain ⟨hs,g₀,hg₀,h⟩ := hm
  refine ⟨hc',hs,g₀,min (Square.threshold r m q) (1/2),hg₀,
    lt_min (Square.threshold_pos ..) (by norm_num),lt_of_le_of_lt (min_le_right ..) (by norm_num),?_⟩
  intro U d g lam hu hU hd hD hg ht h₁ h₂ ρ hρ hρ' j hj β hβ
  obtain ⟨l,hmatches,hh⟩ := h U d hu hU hd hD
  obtain ⟨hl,_,hn⟩ := hh g lam hg ht h₁ h₂ β hβ
  refine ⟨?_,?_⟩
  case refine_2 =>
    intro hb
    have hb₀ := (le_min_iff.mp hb).1
    have hs := hn hb₀ ρ hρ hρ' j hj
    have hl' : |lam| ≤ 11/10 := by rw [abs_of_nonneg (by linarith)]; exact h₂
    refine normal_of hs.1 hs.2 ?_
    filter_upwards [Wake.canonical_flat hmatches hl' hg.le hβ hb₀ 0,
      Track.Tide.band (r:=r) (m:=m) (j:=j) hρ hρ' hj] with n hv hx
    exact hv _ hx
  intro hb hb'
  constructor
  · apply ordered_of
    have he := ((hl hb hb').1.2.2.2.2 ρ hρ hρ' j hj).1
    filter_upwards [he] with n h
    exact ⟨h.1,h.2.1,fun x y hxy => h.2.2 x y hxy (Nat.zero_le _)⟩
  apply aligned_of hC hβ ((hl hb hb').2.2 ρ hρ hρ' j hj).1
    ((hl hb hb').2.2 ρ hρ hρ' j hj).2
  intro t ht' ht''
  have he := Track.Tide.band (r:=r) (m:=m) (j:=j) hρ hρ' hj
  filter_upwards [he,(hl hb hb').2.1 t ht' ht''] with n hn hp
  obtain ⟨γ,w,s,_,_,hmin,hmax,_,_,K,hk,hk',_,hs,hf,hv⟩ := hp _ hn
  refine ⟨K,readout hC hk hk' (lt_of_lt_of_le (by norm_num) hmin.le) hmax
    (fun i => (hs i).2) ?_,Bank.charge_ok hn.ok,hf⟩
  intro x y hxy
  obtain ⟨h₃,h₄⟩ := hv x y hxy (Track.Tide.reached r m n x y hxy (Nat.zero_le _))
  exact ⟨fun i j => (h₃ i j).1,h₄.1⟩

end Result
end Plaquette
