module

public import Plaquette.LumenEnd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A single distance threshold works for every parameter at a prescribed dyadic scale. -/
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

theorem uniform_zoom (N : ℕ) (he : 0 < ε) :
    ∃ l, ∀ a, Big a → Glen.Zoomed a (Choices.radius a) ε N l := by
  obtain ⟨l,h⟩ := Glen.zoom N (a:=1) (h:=(1000:ℝ)⁻¹) zero_lt_one (by norm_num) he
  refine ⟨l,fun a ha => ⟨h.size,?_⟩⟩
  have hv := mul_le_mul_of_nonneg_left h.error (inv_nonneg.mpr ha.pos.le)
  rw [inv_one,one_mul] at hv
  rw [Choices.radius,mul_inv_rev]
  exact hv.trans_eq (by ring)

theorem uniform_order (d : ℕ) (ht : 0 < t) :
    ∃ ε N l, 0 < ε ∧ ∀ a, Big a → Firth.Order a d t ε N l := by
  obtain ⟨ε,δ,N,k,hb⟩ := Briar.prepare (levels d) ht
  obtain ⟨l,hl⟩ := uniform_zoom N hb.pos
  exact ⟨ε,N,l,hb.cut.pos,fun a ha => ⟨δ,k,hb,hl _ ha⟩⟩

end Lumen
end Plaquette
