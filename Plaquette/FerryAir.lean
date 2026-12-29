module

public import Plaquette.FerrySector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The two continuations have the same denominator on the disk by the identity theorem. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Ferry
open scoped Classical
open Filter Topology Polymer Harmonic Seed.Coat Coarse.Choices
variable {n N d m : ℕ} {e f : Bond n} {c : ℤ} {A B : Part n}
  {u v : Current n} {F H : Errors n} {a δ r ε : ℝ} {x y z : Site n} {w w₀ : Winding}

open Coarse.Sky

theorem subtract {f g h u : ℝ → ℂ} {B L : ℝ} (hr : 0 < r)
    (hg : Air.Pair r L B f g) (hh : Air.Pair r L B f h) (hd : 0 < δ)
    (he : ∀ t, |t| < r → g t - h t = δ * u t) :
    Air.Pair r L (B*(2/δ)) f u := by
  obtain ⟨F,G,hF,hG,hg⟩ := hg
  obtain ⟨V,H,hV,hH,hh⟩ := hh
  refine ⟨F,fun z => (G z-H z)/δ,hF,⟨(hG.1.sub hH.1).div_const _,fun t ht => ?_⟩,fun z hz =>
    ⟨(hg z hz).1,(hg z hz).2.1,?_⟩⟩
  · dsimp only
    rw [hG.2 _ ht,hH.2 _ ht,he t ht,mul_div_cancel_left₀ _ (by exact_mod_cast hd.ne')]
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  have h' := (hh z hz).2.2
  rw [hV.unique hF hr hz] at h'
  exact (div_le_div_of_nonneg_right ((norm_sub_le ..).trans
    (add_le_add (hg z hz).2.2 h')) hd.le).trans_eq (by ring)

inductive Walk (x z : Site n) : Site n → ℕ → Prop where
  | endpt : Walk x z z 0
  | next {y y' : Site n} {e : Bond n} {c : ℤ} {k : ℕ}
      (h : Step y y' e c) (he : Safe x z e) (tail : Walk x z y' k) : Walk x z y (k+1)

def feeAt (a : ℝ) (k : ℕ) := 2 * (2/tap a)^k

variable {p q : ℝ → Errors n} {P Q : ℂ → Part n → Current n → ℂ}
open Test Coarse Coarse.Background

theorem Walk.translate {k : ℕ} (path : Walk x z y k)
    (ha : Stretch a (lengthR d)) (hb : Calibrated n d m w₀ (Choices.tiny a) (other a) ε)
    (he : ε ≤ 1/100) (hf : Mist.Line r a p P) (hg : Mist.Line r a q Q)
    (hs : ∀ t, |t| < r → Symm (p t)) (hc : ∀ t, |t| < r → Common x z (p t) (q t))
    (hw : shortBand n (levels d m) w) (hxz : 13440000 ≤ R (x-z)) :
    Air.Pair (Sky.window n a r) (Mist.limitCost n) (feeAt a k)
      (fun v => (exactSum a (p v) 0 0 0:ℂ))
      (fun v => (exactSum a (q v) x y w:ℂ)) := by
  induction path generalizing q Q with
  | endpt =>
    simpa only [feeAt,pow_zero,mul_one] using
      Mist.exact_compare ha hb he hf hg hs hc hw (Or.inr hxz)
  | @next y y' e c k h hi _ ih =>
    have hδ := tap_pos ha.big
    have h₁ := ih (line (e:=e) ha.big h.unit (Set.right_mem_Icc.mpr hδ.le) hg)
      (fun t ht => agree (hc t ht) hi)
    have h₂ := ih (line (e:=e) ha.big h.unit (Set.left_mem_Icc.mpr hδ.le) hg)
      (fun t ht => agree (hc t ht) hi)
    rw [show feeAt a (k+1) = feeAt a k * (2/tap a) by rw [feeAt,feeAt,pow_succ,mul_assoc]]
    refine subtract (window_pos ha.big hf.pos n) h₁ h₂ hδ (fun t ht => ?_)
    exact_mod_cast h.difference ha.big (hg.real (ht.trans_le (Mist.reach_disk ha hb hf.pos))) x w

end Ferry
end Plaquette
