module

public import Plaquette.SkyLink
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Successive scalar extractions add their logarithmic costs. -/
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

variable {η : ℝ} {w : ℂ → Batch n}

open Choices Scale
variable {W₀ X₀ Y₀ C C₀ : ℝ} {D : Background n} {H B : Batch n}

theorem Leg.refl (D : Background n) (s h r : ℝ) (j : ℕ) (V : ℝ) (F : Batch n) :
    Leg D s h r j j V V 0 0 F F :=
  ⟨0,by simp,by simp,fun G hg hm => ⟨G,0,by simp,by simp,hg,hm⟩⟩

theorem Leg.trans {i : ℕ}
    (h₁ : Leg D s h r i j U V X₀ C₀ F H) (h₂ : Leg D s h r j k V W₀ Y₀ C H B) :
    Leg D s h r i k U W₀ (X₀+Y₀) (C₀+C) F B := by
  obtain ⟨x,hx,ex,fx⟩ := h₁
  obtain ⟨y,hy,ey,fy⟩ := h₂
  refine ⟨x+y,(norm_add_le ..).trans ?_,by rw [ex,ey,Complex.exp_add,mul_assoc],?_⟩
  · rw [mul_add,mul_add]
    exact add_le_add hx hy
  intro G hg hm
  obtain ⟨G₁,l,hl,el,ha,hb⟩ := fx _ hg hm
  obtain ⟨G₂,u,hu,eu,hc,hd⟩ := fy _ ha hb
  refine ⟨_,l+u,(norm_add_le ..).trans (add_le_add hl hu),?_,hc,hd⟩
  rw [el,eu,Complex.exp_add,Complex.exp_add]
  ring

theorem Leg.mono (h₁ : Leg D s h r j k V W₀ X₀ C₀ F H) (hx : X₀ ≤ Y₀) (hy : C₀ ≤ C) :
    Leg D s h r j k V W₀ Y₀ C F H := by
  obtain ⟨x,hu,he,ha⟩ := h₁
  refine ⟨x,hu.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hx (sq_nonneg _)) (by norm_num)),he,?_⟩
  intro G h₁ h₂
  obtain ⟨G₁,z,hz,hg,h⟩ := ha G h₁ h₂
  exact ⟨_,z,hz.trans hy,hg,h⟩


end Coarse.Sky
end Plaquette
