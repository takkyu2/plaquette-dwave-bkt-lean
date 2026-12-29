module

public import Plaquette.LumenRange
public import Plaquette.LumenRect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Keep the determinant test and its error uniform for varying electronic cells. -/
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

open Coarse Coarse.Choices Plaquette.Test
variable {d m l N : ℕ} {a b ε : ℝ}

variable {Y : ℕ → Cell O I B} {D₀ : ℕ}

theorem enlarge (h : Alder.Box G V β p M α t ε K D₀ n)
    (he : ε ≤ E) (hd : D₀ ≤ D) (ha : 1/256 < α) (ha' : α ≤ 1/4) (ht : 0 ≤ t) :
    Alder.Box G V β p M 1 t E K D n := by
  refine ⟨h.lower,h.higher,fun w => (h.closed w).trans ?_,?_⟩
  · have hl := leak_pos p n
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_right _ (positive ..)
    rw [one_mul,one_mul,deviation,deviation]
    exact add_le_add_left (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) _
  intro X Y f g hh
  apply (h.test X Y f g fun i j => hd.trans_lt (hh i j)).trans
  gcongr
  linarith

def Coverage (Y : ℕ → Cell O I B) (V : Z → Fin 4 → O) (β p M : ℝ) :=
  ∀ t, 0 < t → t ≤ 1/100 → ∃ D u, Fades u ∧
    ∀ᶠ n in atTop, ∃ K, Alder.Box (Y n) V β p M 1 t (u n) K D n

def Calibrate (G : Cell O I B) (V : Z → Fin 4 → O) (β p M b : ℝ) (n : ℕ) :=
  ∃ a α, Big a ∧ a ≤ b ∧ 1/256 < α ∧ α ≤ 1/4 ∧
    ∀ t, 0 < t → t ≤ 1/100 → ∀ N l e, 0 ≤ e →
      Seed.Reed.Tune n a e t N l →
      (∀ w, Horizon.near n (twice w) → Coarse.Background.shortBand n (l+1) w) →
      Alder.Prepared p M α t n →
      ∃ K, Alder.Box G V β p M α t e K (Firth.floor N l) n

theorem coverage (h : ∀ᶠ n in atTop, Calibrate (Y n) V β p M b n) :
    Coverage Y V β p M := by
  intro t ht ht'
  obtain ⟨D,u,hf,hu⟩ := stages b ht
  refine ⟨D,u,hf,?_⟩
  filter_upwards [hu,h,ready p M ht] with n hn hx hy
  obtain ⟨a,α,ha,hb,hl,hr,hc⟩ := hx
  obtain ⟨N,l,e,hD,he,he',h₁,h₂⟩ := hn a ha hb
  obtain ⟨K,hK⟩ := hc t ht ht' N l e he h₁ h₂ (hy _ hl hr)
  exact ⟨K,enlarge hK he' hD hl hr ht.le⟩

end Lumen
end Plaquette
