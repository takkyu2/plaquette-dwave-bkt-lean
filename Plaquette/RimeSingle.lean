module

public import Plaquette.RimeSignal
public import Plaquette.TideAssembly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The angular estimate on a single row, with the quadratic pressure error. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

open Crystal Canopy
variable {n d : ℕ} {T : Type} [DecidableEq T] [Fintype T] {r : T → T}
    {a : Fin n} {b : Cycle d} {A : Pair T}
variable {τ α : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ]
    {H : α → Sq τ} {l : List α} {F : Grid n d × T → Duo τ α} {D Z : ℝ}
    {S : Type} [Fintype S] {U : S → Pair T}
open Mirror
open Flow (length length_pos)

variable {P Y B w : ℝ} {φ : Form (Grid n d × T)}
open Matrix Filter Topology
open Phase (sn cs size)
variable {V : Cut H l F r D a b}


theorem single_stiffness (cuts : ∀ i k, Cut H l F r D i k)
    (hr : Function.Involutive r) (ha : Flip r A)
    (hp : UniformBound H l F (tint A) P Z) (h : Tide.BlockPrice A P D Y B w n d)
    (hn : 2 ≤ n) (a : Fin n) {i : Cycle d} {V : Cut H l F r D a (i+1)}
    {W : Dial V} {c : T → ℝ} (hc : Charge V (fun _ : Unit => A) W c)
    {β : ℝ} {z : ℝ → ℂ} (hs : ∀ t : ℝ, 0 < t →
      2 * ((z 0).re / (z 0).re - (z t).re / (z 0).re) ≤ β*Mirror.response β z*t^2)
    (hx : Twisted V W Z z) {p : ℝ} (h₀ : 0 ≤ p)
    (hm : p + 2*(Real.exp 4 * Y^2 * (w*w)) ≤ signal (obs H l F Z) A) :
    p^2 ≤ β * Mirror.response β z * ceilingRate Y B * (w*w) := by
  let U := fun _ : Unit => A
  have hb : Brief (obs H l F Z) a U r P D Y B w :=
    ⟨hr,fun _ => ha,fun _ => h.size,fun _ => test cuts ha hp h.size h.two h.four hn a,
     Or.inr inferInstance,h.price,h.size.tiny.le,fun _ _ _ _ _ _ _ => Subsingleton.elim ..⟩
  have ht : Positive (obs H l F Z) (planes a d U) :=
    ⟨⊤,fun _ _ => Submodule.mem_top,fun _ _ => Tide.outside
      (fun _ _ hne => (hne (Subsingleton.elim ..)).elim)⟩
  obtain ⟨c₀,hc₀⟩ := hb.cap hp.part V
  have hu := Rose.response hp.part hc.law (rotor_skew V U) hx hs
    (pressure_limit V U Z) (hb.surface (cuts a) hp.part ht i V) hc₀
  simp only [Fintype.sum_unique,Fintype.card_unit,Nat.cast_one] at hu
  have hl := single_force cuts hr ha hp h.size hn a i V hm
  have he := (pow_le_pow_left₀ (by positivity) hl 2).trans hu
  linarith only [he]

end Rose
end Surface
end Plaquette
