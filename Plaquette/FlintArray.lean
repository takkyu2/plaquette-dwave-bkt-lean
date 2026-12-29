module

public import Plaquette.FlintUnique
public import Plaquette.FlintWalk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! A simple connected bipartite physical array at exactly three quarters filling. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Flint
open Square Result Filter Topology
set_option synthInstance.maxSize 4096
variable {n r m q : ℕ} {g U : ℝ}

theorem graph (hq : 0 < q) (hm : 2*q+1 < m+1) (hg : 0 < g) (n r : ℕ) (U : ℝ) :
    Graph (model r m q U 0 g 1 0) n (weak m g) := by
  refine ⟨tint,fun e => colored (g:=g) e,fun e f => unique (g:=g) (e:=e) (f:=f) hm,?_⟩
  exact connected hg hq

def electrons (r m : ℕ) (n : ℕ) := 3*(2*(m+1))*(2*r+1)*side n^2

theorem exact_count (r m n : ℕ) : loading r m (electrons r m) n = 3/4 := by
  have hp : 0 < (side n:ℝ) := by unfold side;positivity
  rw [loading,electrons]
  push_cast
  field_simp

theorem example_of (hc : Canonical) : Bipartite := by
  unfold Canonical at hc
  unfold Bipartite
  filter_upwards [hc] with c h
  filter_upwards [h] with a ha
  filter_upwards [ha] with m hm
  obtain ⟨hc',hs,g₀,b,hg,hb,hb',h₀⟩ := hm
  refine ⟨hc',hs,min g₀ (1/2),b,lt_min hg (by norm_num),hb,hb',?_⟩
  intro U g hu hv h₁ h₂
  have he := le_min_iff.mp h₂
  refine ⟨strength h₁ he.2 m,fun n => ⟨graph (by positivity) hs h₁ n _ _,exact_count _ _ _⟩,?_⟩
  refine h₀ U 0 g 1 hu hv (by norm_num) (by norm_num) h₁ he.1 (by norm_num) (by norm_num)
    (3/4) (by norm_num) (by norm_num) (electrons _ _) ?_
  exact tendsto_const_nhds.congr fun n => (exact_count ..).symm

end Flint
end Plaquette
