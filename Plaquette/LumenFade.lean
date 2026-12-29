module

public import Plaquette.LumenCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Reading a pair winding with an error negligible even at the diameter. -/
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

theorem Fades.add (h : Fades u) (g : Fades v) : Fades (fun n => u n+v n) :=
  ⟨by simpa only [add_zero] using h.zero.add g.zero,
    by simpa only [add_zero,mul_add] using h.log.add g.log,fun n => add_nonneg (h.nn n) (g.nn n)⟩

theorem Fades.mul (h : Fades u) (hv : ∀ n, 0 ≤ v n) {a : ℝ}
    (g : Tendsto v atTop (𝓝 a)) : Fades (fun n => u n * v n) :=
  ⟨by simpa only [zero_mul] using h.zero.mul g,
    by simpa only [zero_mul,mul_assoc] using h.log.mul g,fun n => mul_nonneg (h.nn n) (hv n)⟩

theorem fades_leak (p : ℝ) (i : ℕ) : Fades (fun n => (side n:ℝ)^i * leak p n) := by
  have hh (n : ℕ) := mul_nonneg (pow_nonneg (Flux.side_pos n).le i) (leak_pos p n)
  refine ⟨goes_away p i,squeeze_zero (fun n => mul_nonneg (ell_nn n) (hh n)) ?_
    (goes_away p (i+1)),hh⟩
  intro n
  rw [pow_succ',mul_assoc]
  exact mul_le_mul_of_nonneg_right (ell_le n) (hh n)

def once : Winding := fun i => if i then 0 else 1
def bead (K : ℝ) := Real.exp (-1/(2*K))

def distanceError (p : ℝ) (u : ℕ → ℝ) (n : ℕ) :=
  deviation (5*u n) (leak p n) + (side n:ℝ)^2 * leak p n * shell (twice once)

theorem mild (h : Fades u) (p : ℝ) : Fades (distanceError p u) := by
  have hl : Fades (leak p) := by simpa using fades_leak p 0
  have ha := h.mul (v:=fun n => 5*(1+leak p n)) (fun n => by have := hl.nn n; positivity)
    ((hl.zero.const_add 1).const_mul 5)
  have hb := (fades_leak p 2).mul (fun _ => (shell_pos (twice once)).le) tendsto_const_nhds
  rw [show distanceError p u = (fun n => u n*(5*(1+leak p n)) + leak p n +
      (side n:ℝ)^2 * leak p n * shell (twice once)) by
        funext n;unfold distanceError deviation;ring]
  exact (ha.add hl).add hb

def ratio (G : Cell O I B) (k : Option ℕ) (β : ℝ) (n : ℕ) :=
  closedRatio G k β n (twice once)

theorem distance (hb : Alder.Box G V β p M α t (u n) K D n)
    (hu : 0 ≤ u n) (hn : Horizon.near n (twice once)) :
    |ratio G none β n - bead K| ≤ distanceError p u n := by
  have hw : wind K (0:Site n) 0 once = bead K := by
    norm_num [wind,Fintype.sum_bool,Height.drift,once,bead]
  have hh := hb.closed (twice once)
  rw [gain_self,one_mul,marked,one_mul,one_mul,toll,ite_eq_left hn,add_zero,hw] at hh
  have hk : 0 < K := by linarith only [hb.lower]
  refine hh.trans (add_le_add_left (mul_le_of_le_one_right ?_ ?_) _)
  · have := leak_pos p n
    unfold deviation;positivity
  rw [← hw]
  exact wind_le hk ..

end Lumen
end Plaquette
