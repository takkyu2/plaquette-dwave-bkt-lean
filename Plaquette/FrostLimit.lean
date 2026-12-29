module

public import Plaquette.FrostSpan
public import Plaquette.WillowFloor
public import Plaquette.WillowDimer
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A uniform lower bound on the curvature of the electronic spectral minimum. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol.Dimer.Fold.Frost
open Matrix Tensor Plaquette.Lattice Surface Crystal Mirror Surface.Bins Mol.Optic
open scoped Plaquette.Seven Kronecker Matrix.Norms.L2Operator
set_option synthInstance.maxSize 4096
variable {n d R K N m : ℕ} {g β δ : ℝ} {X ι κ : Type}
    [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

open Crystal.Light.Aurora (start)
set_option maxHeartbeats 1100000

theorem clock_scale (hm : Mesh m δ) (hg : 0 < g) (hi : g ≤ 1/10^1000) :
    Optic.unit m δ*g^2 ≤ 1 := by
  rw [Optic.unit,hm.span_eq]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg.le (ArrayData.relax_more hi) 2) (by norm_num)).trans
    (by norm_num)

theorem deep_response (S : Solid n) (hl : 10^25 ≤ d) (he : Even d) (hg : 0 < g) (hi : g ≤ 1/10^1000)
    (hb : 0 < β) (hc : start n d ≤ β*g^2) (ht : 10^28 ≤ β*g^2)
    (a : Fin n) (b : Cycle d) :
    1/10^44*g^2*Flow.length d^(n-2) ≤
      Mirror.response β (twistZ (S.physical d g) a b g S.ξ S.ζ β) := by
  have hd : 0 < d := by omega
  obtain ⟨m,δ,hm⟩ := choose_mesh
  obtain ⟨R,K,w,h⟩ := Tide.schedule S.lower hl hb ht hm.upos (clock_scale hm hg hi)
  exact bound S hd he hg hb hm h (signal S hd he (by omega) hg hi hb hc hm h) a b

theorem response (S : Solid n) (hl : 10^25 ≤ d) (he : Even d) (hg : 0 < g) (hi : g ≤ 1/10^1000)
    (hb : 0 < β) (hc : start n d ≤ β*g^2)
    (a : Fin n) (b : Cycle d) :
    1/10^44*g^2*Flow.length d^(n-2) ≤
      Mirror.response β (twistZ (S.physical d g) a b g S.ξ S.ζ β) := by
  rcases le_or_gt (10^28) (β*g^2) with ht|ht
  · exact deep_response S hl he hg hi hb hc ht a b
  have hd : 0 < d := by omega
  obtain ⟨m,δ,hm⟩ := choose_mesh
  obtain ⟨K,w⟩ := window_exists hm hg hi hc
  have hq : 0.0008 ≤ Q S hd g β δ K m (spread n d) :=
    long_lower (S.data hd) (S.transfer hd) w hg hi hb (by linarith only [Light.Aurora.hot n d,hc])
      (small_time S.lower hl ht) (S.warm_east hd he (by omega) hg hi hb hc)
  exact one_bound S hd he hg w a b hb (enough S.lower S.upper hl hc w)
    ((by norm_num : (0.0007:ℝ) ≤ 0.0008).trans hq)

theorem dimer_floor {U D μ t α r ξ ζ : ℝ} (hP : Range n U D μ t α r ξ ζ)
    (hg : 0 < g) (hi : g ≤ 1/10^1000) (hl : 10^25 ≤ d) (he : Even d)
    (a : Fin n) (b : Cycle d) :
    Willow.Floor (twisted (h n d U D μ t α r ξ ζ g) a b g ξ ζ) g
      (start n d) (1/10^44*g^2*Flow.length d^(n-2)) := by
  apply Willow.floor_of_cold (dimer_curved a b hP hg (by omega) he) hg
  intro β hb hc
  obtain ⟨S,hs,_,hx,hz⟩ := hP.realize
  rw [← hs d g,← hx,← hz]
  exact response S hl he hg hi hb hc a b

end Mol.Dimer.Fold.Frost
end Plaquette
