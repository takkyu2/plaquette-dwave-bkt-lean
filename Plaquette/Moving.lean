module

public import Plaquette.FlowState
public import Plaquette.FlowScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Finite sums with continuously moving frequencies. The total charge is an integer index. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
    {F : Batch n} {i l : Bool} {t : ℝ}

variable {S T : Set ℝ} {P₀ Q₀ : ℝ → Packet n} {c : ℝ → ℂ}
    {p : ℝ → Batch n} {r : ℝ → ℝ}


inductive Moves (S : Set ℝ) : (ℝ → Packet n) → Prop where
  | atom (m : ℤ) {z : ℝ → Test.Z n} (hc : ContinuousOn z S) :
      Moves S (fun x => mon (m,z x))
  | add {u v : ℝ → Packet n} (a : Moves S u) (b : Moves S v) :
      Moves S (fun x => u x + v x)
  | scale {u : ℝ → Packet n} (a : Moves S u) {c : ℝ → ℂ} (b : ContinuousOn c S) :
      Moves S (fun x => c x • u x)

namespace Moves

theorem mono (a : Moves S P₀) (h : T ⊆ S) : Moves T P₀ := by
  induction a with
  | atom m hc => exact .atom m (hc.mono h)
  | add _ _ hu hv => exact hu.add hv
  | scale _ hc hu => exact hu.scale (hc.mono h)

theorem constant (S : Set ℝ) (P : Packet n) : Moves S (fun _ => P) := by
  induction P using packet_induction with
  | atom z => exact .atom z.1 continuousOn_const
  | add _ _ hu hv => exact hu.add hv
  | scale c _ hu => exact hu.scale continuousOn_const

theorem sub (a : Moves S P₀) (b : Moves S Q₀) : Moves S (fun x => P₀ x - Q₀ x) := by
  simpa [sub_eq_add_neg] using a.add (b.scale (continuousOn_const (c:=(-1:ℂ))))

theorem mult (a : Moves S P₀) (b : Moves S Q₀) : Moves S (fun x => P₀ x * Q₀ x) := by
  induction b with
  | add _ _ hu hv => simpa only [mul_add] using hu.add hv
  | scale _ hc hu => simpa only [mul_smul_comm] using hu.scale hc
  | @atom l w hw =>
    induction a with
    | add _ _ hu hv => simpa only [add_mul] using hu.add hv
    | scale _ hc hu => simpa only [smul_mul_assoc] using hu.scale hc
    | atom m hz =>
      simp only [mon_mul,Prod.mk_add_mk]
      exact .atom (m+l) (hz.add hw)

theorem action (a : Moves S P₀) {U : Tagged n → ℂ} (h : Regular U) :
    ContinuousOn (fun x => act (P₀ x) U) S := by
  induction a with
  | @atom m z hz =>
    simp only [act_mon]
    have hh : Continuous (fun y : Test.Z n => U (m,y)) :=
      continuous_iff_continuousAt.mpr fun y => (h m y).continuousAt
    exact hh.comp_continuousOn hz
  | add _ _ hu hv => simp only [act_add]; exact hu.add hv
  | scale _ hc hu => simp only [act_smul]; exact hc.mul hu

theorem roll_on (a : Moves S P₀) (j k : ℕ) : Moves S (fun x => roll j k (P₀ x)) := by
  unfold roll
  induction a with
  | @atom m z hz =>
    simp only [evolve_unit]
    refine (Moves.atom m hz).scale ?_
    have hh : Continuous (fun y : Test.Z n => cook (part n j k) (m,y)) :=
      continuous_iff_continuousAt.mpr fun y => (cook_regular _ m y).continuousAt
    exact hh.comp_continuousOn hz
  | add _ _ hu hv => simp only [map_add]; exact hu.add hv
  | scale _ hc hu => simp only [map_smul]; exact hu.scale hc

end Moves

end Coarse
end Plaquette
