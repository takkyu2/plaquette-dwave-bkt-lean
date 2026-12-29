module

public import Plaquette.MolAlcoveOdd
public import Plaquette.MolAlcovePart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-! Charge-sector cost of a local current from the odd-occupation projection. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol
open scoped Plaquette.Seven
open Matrix Tensor NormedSpace Mol.Cellar.Duo
open Plaquette.Alcove (mean mass State positive upper slice slice_proj weights leakage
  mean_one swap swap_identity minute)
namespace Alcove
open Mol.Track Mol.Seam Plaquette.Track
set_option synthInstance.maxSize 4096
variable {τ : Type} [Fintype τ] [DecidableEq τ] {n r m : ℕ}
    {l : Levels} {U d β g b : ℝ} {j k : ℤ}
    {f : Amplify (Space n r m) τ} {V : Bond n → Sq τ} {Y : Sq τ}

open Mol.Cellar.Wire
open Square (changeEdge twoWay)
variable {P : Tuning} {c : ℝ} {x y : Site n}

open Plaquette.Odd Net
open Plaquette.Alcove (mono active_bound)
open scoped symmDiff
variable {G : Sq (Seam.Labels n r m)} [Nonempty (Seam.Labels n r m)]
  (h : Crystal (doubled n r m) P.l P.U P.d β (P.g*reachCost r m) G)
  (hs : State ((-β) • G) (slice (doubled n r m) j))
  (ht : Crest.Cheap (weights (doubled n r m) ((-β) • G)) j)

include h hs ht in
theorem touch {e : Bond n} {B : Sq (Seam.Labels n r m)} {t : ℝ}
    (hn : 0 ≤ P.g) (htm : startTime r m ≤ β) (hb : β*P.g^2 ≤ hotScale r m)
    (hw : Incident e B (t * (P.g*(enlarged m/2)))) (ht' : 0 ≤ t) :
    -β * mean ((-β) • G) (slice (doubled n r m) j) B ≤ t*(1/4) := by
  let s := P.g * reachCost r m
  let E : Sq (Seam.Labels n r m) := oddAt pbit e.1
  let ω := mean ((-β) • G) (slice (doubled n r m) j)
  have hq : Projection E := event_proj _
  have hy : Bound B (t*s) :=
    hw.cost.mono (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by linarith [enlarged_nn m,enlarged_le r m]) hn) ht')
  have ha := active_bound hs hq hy (mul_nonneg ht' h.nn) hw.flip
  have he := mono hs (odd_limit P.l e.1)
  rw [map_sum] at he
  have hβ := h.mild.nn
  have h₁ : β * (2 * s * Real.sqrt (ω E)) ≤ 1/4 := by
    refine odd_small htm hb (positive hs hq.nonneg) ?_
    refine (mul_le_mul_of_nonneg_left he
      (mul_nonneg hβ (by norm_num [gap] : 0 ≤ gap))).trans ?_
    rw [Finset.mul_sum,← nsmul_eq_mul,← card_univ,← sum_const]
    refine sum_le_sum fun z _ => ?_
    obtain ⟨W,hW,hc,_⟩ := h.near e.1 z
    exact escape _ _ h.ground hs ht hβ hW h.nn hc
  have h₂ := mul_le_mul_of_nonneg_left (le_trans (neg_le_abs _) ha) hβ
  unfold ω at h₁
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ ht']

include h hs ht in
theorem toll {B : Bond n → Sq (Seam.Labels n r m)} {t : Bond n → ℝ}
    {H : Sq (Seam.Labels n r m)} (hy : G = H + ∑ e, B e)
    (hn : 0 ≤ P.g) (htm : startTime r m ≤ β) (hb : β*P.g^2 ≤ hotScale r m)
    (ht₀ : ∀ e, 0 ≤ t e)
    (hf : ∀ e, Incident e (B e) (t e * (P.g*(enlarged m/2)))) :
    mean ((-β) • G) (slice (doubled n r m) j) ((-β) • G - (-β) • H) ≤ (∑ e, t e)*(1/4) := by
  have he : (-β) • G - (-β) • H = (-β) • ∑ e, B e := by rw [hy,smul_add,add_sub_cancel_left]
  rw [he,map_smul,map_sum,smul_eq_mul,Finset.mul_sum,Finset.sum_mul]
  exact sum_le_sum fun e _ => touch h hs ht hn htm hb (hf e) (ht₀ e)

end Alcove
end Mol
end Plaquette
