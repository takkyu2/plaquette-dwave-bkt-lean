module

public import Plaquette.StemLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The thermodynamic pressure via open patches of fixed and then increasing side. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Stem
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D L i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {F H : Errors n} {A B S T : Part n} {u v j : Current n}

theorem pressure_limit {G : ∀ n, Errors n} (ha : Big a)
    (hc : ∀ n d, Consistent (G d) (G n)) (he : ∀ n, Costed a (G n)) :
    Limit (fun n => pressure a (G n)) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  have ht := (tendsto_const_nhds (x:=67232*rentSum a)).div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨d,hd,h⟩ := ((eventually_ge_atTop 8404).and (ht.eventually (gt_mem_nhds hε))).exists
  refine ⟨2*d^2,fun m hm => ?_⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (match_pressure (he m) (he _) ha (hc m d) (hc _ d) hd
    (by unfold side;omega) (by unfold side;omega)) h

end Stem
end Plaquette
