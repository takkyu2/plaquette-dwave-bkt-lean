module

public import Plaquette.SquareBlockPrice
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! From a short square-clock quadratic form to the equilibrium response on a long circle. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Surface
open Matrix Tensor Mirror Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace SquareBlock
open Crystal Local Plaquette.Lattice
set_option synthInstance.maxSize 4096
variable {n d M m R N : ℕ} {g β : ℝ} {X ι : Type} [Fintype X] [DecidableEq X]
    [Fintype ι] [DecidableEq ι]

open Crystal.Layer Crystal.Canopy Phase
variable (hd : 0 < d) (hn : 64 + 2*n ≤ 70)

theorem bound (he : Even d) (hg : 0 < g) (hβ : 0 < β) (h₂ : 2 ≤ n)
    {w : ℝ} (h : Tide.Budget n d 1 g β R m w)
    (hm : 0.0007 ≤ responseQ hd hn g β m (fun _ => (volume n d)⁻¹))
    (a : Fin n) (b : Cycle d) :
    1/10^44*g^2*Flow.length d^(n-2) ≤ Mirror.response β (Crystal.Z (squares 64 tuned g) g β a b) := by
  let _ : NeZero R := ⟨h.blocks.ne'⟩
  have ht : 80*(R*m:ℕ) ≤ β := by simpa using h.bound
  apply h.force h₂ zero_lt_one hβ
  obtain ⟨k,rfl⟩ : ∃ k : Cycle d, b = k+1 := ⟨b-1,by abel⟩
  let f := positions n d 64
  have hs := (network hd hn).ham_sym g
  have hdur : ((reel (R*m)).map (width β)).sum =
      (([none] ++ active m).map (width β)).sum := (time_span β _).trans (time_span β m).symm
  rw [responseQ,← uniform] at hm
  exact Tide.assembly (K:=(network hd hn).ham g) (D:=width β) (w:=width β)
    (a:=fun s : Fin R => move 64 m s) (i:=a) (k:=k)
    (cut hd hn he hg ht) (fun _ => (absolute hd hn g ht).uniform _) invol (Tide.attenuate_flip (flip _ _)) (fun _ _ => rfl)
    (separate _ _) (block h hg) h.small h₂ (series f R m β) hs (thermalZ_pos hd hn g β) (reflected hs β m)
    (fun i => Tide.attenuate_parity (parity f m (plane a i) false))
    (fun i => Tide.attenuate_parity (parity f m (plane a i) true))
    hdur (off f _) (charge hd hn he hg a (k+1) R m ht)
    (Rose.strict_loss (crystal_response he tuned hg hβ a (k+1))) (twist hd hn he hg ht a (k+1)) (by norm_num [Tide.threshold])
    (h.signal hm)

end SquareBlock
end Surface
end Plaquette
