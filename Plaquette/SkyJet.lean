module

public import Plaquette.FullCompare
public import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! At a fixed trial width the modes do not move. Only their coefficients vary. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Coarse.Sky
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d m : ℕ} {X Y : Label n} {o x y : Site n}
    {P Q : Packet n} {F G : Batch n} {i l : Bool} {t u : ℝ}
    {a s h b r M N ρ E R T U V : ℝ} {z : ℂ} {v : State n} {D₀ : Background n}

variable {S W : Set ℂ} {P₀ Q₀ : ℂ → Packet n} {c : ℂ → ℂ}
    {p : ℂ → Batch n} {f₀ : ℂ → ℂ}

inductive Jet (S : Set ℂ) : (ℂ → Packet n) → Prop where
  | fixedPacket (P : Packet n) : Jet S (fun _ => P)
  | add {u v : ℂ → Packet n} (a : Jet S u) (b : Jet S v) : Jet S (fun x => u x + v x)
  | scale {u : ℂ → Packet n} (a : Jet S u) {c : ℂ → ℂ} (b : DifferentiableOn ℂ c S) :
      Jet S (fun x => c x • u x)

namespace Jet

theorem constant (S : Set ℂ) (p : Packet n) : Jet S (fun _ => p) := .fixedPacket _

theorem mono (a : Jet S P₀) (h : W ⊆ S) : Jet W P₀ := by
  induction a with
  | fixedPacket => exact .fixedPacket _
  | add _ _ hu hv => exact hu.add hv
  | scale _ hc hu => exact hu.scale (hc.mono h)

theorem sub (a : Jet S P₀) (b : Jet S Q₀) : Jet S (fun x => P₀ x - Q₀ x) := by
  have ht : DifferentiableOn ℂ (fun _ : ℂ => (-1:ℂ)) S := differentiableOn_const _
  simpa [sub_eq_add_neg] using a.add (b.scale ht)

theorem mult (a : Jet S P₀) (b : Jet S Q₀) : Jet S (fun x => P₀ x * Q₀ x) := by
  induction b with
  | add _ _ hu hv => simpa only [mul_add] using hu.add hv
  | scale _ hc hu => simpa only [mul_smul_comm] using hu.scale hc
  | fixedPacket =>
    induction a with
    | add _ _ hu hv => simpa only [add_mul] using hu.add hv
    | scale _ hc hu => simpa only [smul_mul_assoc] using hu.scale hc
    | fixedPacket => exact .fixedPacket _

theorem action (a : Jet S P₀) (U : Tagged n → ℂ) :
    DifferentiableOn ℂ (fun x => act (P₀ x) U) S := by
  induction a with
  | fixedPacket => exact differentiableOn_const _
  | add _ _ hu hv => simp only [act_add]; exact hu.add hv
  | scale _ hc hu => simp only [act_smul]; exact hc.mul hu

theorem roll_on (a : Jet S P₀) (j k : ℕ) : Jet S (fun x => roll j k (P₀ x)) := by
  unfold roll
  induction a with
  | fixedPacket => exact .fixedPacket _
  | add _ _ hu hv => simp only [map_add]; exact hu.add hv
  | scale _ hc hu => simp only [map_smul]; exact hu.scale hc

end Jet

end Coarse.Sky
end Plaquette
