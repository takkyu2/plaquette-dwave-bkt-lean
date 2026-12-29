module

public import Plaquette.MolWakeOpen
public import Plaquette.MolWakeClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Two-angle free-energy flatness at all sufficiently high scaled temperatures. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Matrix Tensor NormedSpace Net Filter Topology
open Plaquette.Wake
open Mol.Track Mol.Seam Mol.Cellar.Wire
open Mol.Alcove (Band Indices Enough regularity slice_cut bounded real_sector mild toll enough_boxes)
open Plaquette.Alcove (mean State slice weights slice_proj cut cut_pos cut_basic cut_change at_end)
open Square (changeEdge change_symm real_delta total_loss scaled_loss)
namespace Still
set_option synthInstance.maxSize 4096
variable {n r m u : ℕ} {P : Tuning} {c β : ℝ}
    {θ w a : LinkField n} {x : Site n} {s : Finset (Bond n)}
    {G : Cell (Molecule.Orb r m) (Molecule.Inside r m) (Molecule.Channel m)}

theorem direct (h : Cheap P r m c) (ht : β ≤ startTime r m) (hβ : 0 ≤ β)
    (hb : β*P.g^2 ≤ hotScale r m) : Net.hot (β * budget (hub P r m c)) := by
  have hu : β*P.g*reachCost r m ≤ 1 := by
    have he := (mul_le_mul_of_nonneg_right ht
      (mul_nonneg hβ (sq_nonneg (P.g*reachCost r m)))).trans (bound_time hb hβ)
    nlinarith only [he,sq_nonneg (β*P.g*reachCost r m - 1)]
  have hv := mul_le_mul_of_nonneg_left h.budget_bound hβ
  have hr := mul_le_mul_of_nonneg_left (enlarged_le r m) (mul_nonneg hβ h.pos)
  unfold Net.hot
  unfold enlarged at hr
  linarith only [hu,hv,hr,mul_nonneg hβ (budget_nonneg (hub P r m c))]

theorem fixed (h : Cheap P r m c) (h₀ : P.γ = 0) (hβ : 0 < β)
    (hb : β*P.g^2 ≤ hotScale r m) :
    ∀ᶠ n in atTop, ∀ k : ℕ, Tide.Range n r m k →
      Flat (hub P r m c) n (some k) β := by
  filter_upwards [enough_boxes (hub P r m c) β,Mol.Alcove.fixed h h₀ hβ.le hb,late β] with
    n hn hf hl k hk
  have hv := Bank.charge_ok hk.ok
  refine flat _ hv hβ ?_ (hf k hk.in_band hv) hl
  rcases le_total β (startTime r m) with ht|ht
  · exact elementary _ hv hβ.le (direct h ht hβ.le hb)
  exact canonical h h₀ ht hb hn hv hk.in_band

theorem reservoir (h : Cheap P r m c) (hβ : 0 < β)
    (hb : β*P.g^2 ≤ hotScale r m) :
    ∀ᶠ n in atTop, Flat (hub P r m c) n none β := by
  filter_upwards [late β] with n hn
  refine flat _ (Bank.full_ok _) hβ ?_ (h.hot hβ.le hb n) hn
  rcases le_total β (startTime r m) with ht|ht
  · exact elementary _ (Bank.full_ok _) hβ.le (direct h ht hβ.le hb)
  exact grand h hβ.le (cold_part hb hβ.le ht) n

end Still
end Mol
end Plaquette
