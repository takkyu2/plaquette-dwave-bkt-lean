module

public import Plaquette.PrismCayley
public import Plaquette.PrismScan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Propagation of the integer residual bounds through the two positive shifts. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix
namespace Prism

open Data
variable {U d μ t α E : ℝ} {x y : Vec} (p : Region U d μ t α)
    (u : Verified (h U d μ t α) x y E) (m : Mark)

include p

theorem near_A :
    Size (guess Data.pair m false - (clean_of u).RA *ᵥ ket x y m) (0.00027) := by
  have l := solve_error p u m Data.pair false PrismScanComplete
  have q := l.add (column_close u m) (by norm_num) (by norm_num)
  change Size (_ - source m + (source m - ket x y m)) _ at q
  rw [sub_add_sub_cancel] at q
  apply compare (a:=0.0192) (clean_of u) (by norm_num)
  exact q.mono (by norm_num) (by norm_num [pole])

theorem rem_A :
    Size (remA Data.pair m - (clean_of u).TA *ᵥ ket x y m) (0.000012) := by
  rw [remA,Clean.ta]
  exact size_update _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
    (column_close u m) (near_A p u m) (by norm_num)

theorem near_B :
    Size (guess Data.pair m true - (clean_of u).RB *ᵥ ((clean_of u).TA *ᵥ ket x y m)) (0.00002) := by
  have l := solve_error p u m Data.pair true PrismScanComplete
  have q := l.add (rem_A p u m) (by norm_num) (by norm_num)
  change Size (_ - remA Data.pair m + (remA Data.pair m - _)) _ at q
  rw [sub_add_sub_cancel] at q
  apply compare (a:=0.81) (clean_of u) (by norm_num)
  exact q.mono (by norm_num) (by norm_num [pole])

theorem rem_B :
    Size (remB Data.pair m - (clean_of u).both *ᵥ ket x y m) (0.000045) := by
  rw [remB,Clean.both,← mulVec_mulVec,Clean.tb]
  exact size_update _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
    (rem_A p u m) (near_B p u m) (by norm_num)

end Prism

end Seven
end Plaquette
