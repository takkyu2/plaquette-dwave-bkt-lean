module

public import Plaquette.LumenFade
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Logarithmic stability of the finite-volume Gaussian normalization. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Lumen
open scoped Classical
open Filter Topology Harmonic Horizon PairLimit Flux
variable {O I B Z : Type} [Fintype O] [DecidableEq O] [Fintype I] [Fintype B]
    {n D : ℕ} {K M p α t E β : ℝ} {x y : Site n} {i j : Z}
    {G : Cell O I B} {V : Z → Fin 4 → O}

open SpinWave Height Alder
set_option synthInstance.maxSize 4096

variable {u v κ Q : ℕ → ℝ} {Y : ℕ → Cell O I B} {φ : ℕ → ℕ}

theorem log_one {r s b e : ℝ} (hb : 0 < b) (hr : b ≤ r) (hs : b ≤ s) (he : r-s ≤ e) :
    Real.log r - Real.log s ≤ |e| / b := by
  have ht := hb.trans_le hs
  rw [← Real.log_div (hb.trans_le hr).ne' ht.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos (hb.trans_le hr) ht)).trans ?_
  rw [← div_self ht.ne',← sub_div]
  exact (div_le_div_of_nonneg_right (he.trans (le_abs_self _)) ht.le).trans
    (div_le_div_of_nonneg_left (abs_nonneg _) hb hs)

theorem robust {r s b e : ℝ} (hb : 0 < b) (hr : b ≤ r) (hs : b ≤ s) (he : |r-s| ≤ e) :
    |Real.log r - Real.log s| ≤ e / b := by
  have hh := (abs_nonneg _).trans he
  refine abs_sub_le_iff.mpr ⟨?_,?_⟩
  · simpa only [abs_of_nonneg hh] using log_one hb hr hs ((le_abs_self _).trans he)
  have hf : s-r ≤ e := (le_abs_self _).trans ((abs_sub_comm s r).trans_le he)
  simpa only [abs_of_nonneg hh] using log_one hb hs hr hf

theorem toll_charge (x y : Site n) :
    0 ≤ resistance x y ∧ resistance x y ≤ 2688000*ell n := by
  constructor
  · exact le_trans (div_nonneg (Real.log_nonneg (by simp)) (by norm_num)) (resistance_lower x y)
  refine (resistance_upper x y).trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) ?_) (by norm_num))
  exact_mod_cast show 1+R (x-y) ≤ side n by
    have := R_size (x-y);unfold side at *;omega

def renorm (q : ℝ) (x y : Site n) := Real.exp (-Real.log q * resistance x y)

theorem renorm_exact (K : ℝ) (x y : Site n) : renorm (bead K) x y = Horizon.gain K x y := by
  rw [renorm,bead,Real.log_exp,Horizon.gain]
  congr 1
  ring

theorem cost_diff {q s b e : ℝ} (hb : 0 < b) (hq : b ≤ q) (hs : b ≤ s)
    (he : |q-s| ≤ e) (x y : Site n) :
    |(-Real.log q * resistance x y)-(-Real.log s * resistance x y)| ≤
      2688000*(ell n*e)/b := by
  obtain ⟨h₁,h₂⟩ := toll_charge x y
  rw [← sub_mul,abs_mul,abs_of_nonneg h₁,neg_sub_neg,abs_sub_comm]
  refine (mul_le_mul (robust hb hq hs he) h₂ h₁ (div_nonneg ((abs_nonneg _).trans he) hb.le)).trans_eq ?_
  ring

end Lumen
end Plaquette
