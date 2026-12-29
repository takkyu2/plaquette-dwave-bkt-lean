module

public import Plaquette.UniformAxis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Homogeneous scale step for a scalar coefficient and a signed invariant family. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d a : ℕ} {X Y Z₀ : Label n} {s h M N W b : ℝ}
    {P Q : Packet n} {o : Site n}
variable {α : Type} {G H J : Contact α} {A B C D E U V : Finset α} {x y : α}
    {X₀ Y₀ : α → Label n} {p u : α → Packet n} {w : α → ℂ} {m v : α → ℝ}

variable {F K L : Batch n} {q w₀ : Label n → ℝ} {r t₀ p₀ : ℝ} {t : ℂ}


structure State (n : ℕ) where
  F : Batch n
  t : ℝ

namespace State
variable (v : State n)

def raw (j : ℕ) := family j v.F v.t
def packet (j : ℕ) := assembly j (v.raw j)
def takeOut (j k : ℕ) := divisor j k v.F v.t
def advance (j k : ℕ) : State n :=
  ⟨remainder j k v.F v.t,changeT j k v.F + v.t⟩

structure Live (s h : ℝ) (j : ℕ) (r U : ℝ) : Prop where
  good : Sized s h j r v.F U
  sym : Uniform j v.F
  ready : v.t = 0 ∨ dial j ≤ 1

variable {v} {ρ : ℝ} (g : v.Live s h j r M) (c : Setup n s h j k b r ρ)
    (hs : enough b r 1 (capacity M v.t))

include g c

theorem Live.increase : |(v.advance j k).t - v.t| ≤ axisCost h*M := by
  rw [advance,add_sub_cancel_right]
  exact c.increase g.good (g.sym.isotropic k c.wide.patch g.good.support)

include hs

theorem Live.equality :
    v.takeOut j k ≠ 0 ∧ roll j k (v.packet j) =
      v.takeOut j k • (v.advance j k).packet k := by
  have h := c.exact g.good g.sym.even (t:=v.t)
    (g.ready.imp_left (fun hz => by rw [hz,Complex.ofReal_zero])) hs
  rw [(g.sym.isotropic k c.wide.patch g.good.support).next,← Complex.ofReal_add] at h
  exact h

theorem Live.advance (hu : grow b*ρ*M + quadRate r b * capacity M v.t ^ 2 ≤ N) :
    (v.advance j k).Live s h k r N :=
  ⟨(c.remainder g.good g.sym.even (t:=v.t)
    (g.ready.imp_left (fun hz => by rw [hz,Complex.ofReal_zero])) hs).mono hu,
    g.sym.next _ _ c.wide.patch g.good.support, Or.inr c.wide.dial_le⟩

end State

end Coarse
end Plaquette
