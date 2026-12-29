module

public import Plaquette.GlenLocal
public import Plaquette.GlenTame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A single auxiliary observation scale works for every required local patch. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test Matrix
open Height hiding flat
namespace Glen
open Harmonic Canopy Background Loam

variable {n j k l d r L N : ℕ} {X Y : Label n} {o x y z : Site n} {F G : Batch n}
    {s h a t ε δ : ℝ} {D H : Background n} {u v : Winding} {b : Bool}


open Filter Topology

def view (N : ℕ) := N + margin N + 10 + 1

structure Zoomed (a h ε : ℝ) (N l : ℕ) : Prop where
  size : view N ≤ 149*spanR l
  error : a⁻¹*(2*(view N:ℝ)*limit l) ≤ ε*(h/4)/4/4*(lengthR N)⁻¹^2

theorem zoom (N : ℕ) (_ha : 0 < a) (hh : 0 < h) (he : 0 < ε) :
    ∃ l, Zoomed a h ε N l := by
  have ht : Tendsto limit atTop (𝓝 0) := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)).const_mul (1/10000)
    unfold limit
    simpa [lengthR,spanR,inv_pow] using ht
  have hl := (ht.const_mul (2*(view N:ℝ))).const_mul a⁻¹
  rw [mul_zero,mul_zero] at hl
  have hL := lengthR_pos N
  have hp : 0 < ε*(h/4)/4/4*(lengthR N)⁻¹^2 := by positivity
  obtain ⟨l,h₀,h₁⟩ := ((eventually_ge_atTop (view N)).and
    (hl.eventually (ge_mem_nhds hp))).exists
  have h₂ : l < spanR l := Nat.lt_two_pow_self
  exact ⟨l,by omega,h₁⟩

def distance (N l : ℕ) := max (reach0 l) (N+reach0 N)

theorem Zoomed.patch (w : Zoomed a h ε N l)
    (ha : 0 < a) (hs : a ≤ s) (hh : 0 ≤ h) (he : 0 ≤ ε)
    (hx : distance N l < R (o-x)) (hy : distance N l < R (o-y))
    (hu : shortBand n (l+1) u) (hv : shortBand n (l+1) v) (b : Bool)
    (hj : j ≤ N) (hk : k ≤ N) (hd : d ≤ N) :
    Patch s h (anchor (Loam.drift (line b o x u) (line b o y v)) s o) ε j k
      (line b o x u) (line b o y v) o d := by
  obtain ⟨hx,hx'⟩ := max_lt_iff.mp hx
  obtain ⟨hy,hy'⟩ := max_lt_iff.mp hy
  constructor
  · intro X hs'
    have ht : d+reach0 j ≤ N+reach0 N :=
      Nat.add_le_add hd (Nat.mul_le_mul_left _ (span_mono hj))
    rw [region_same (ht.trans_lt hx') b u hs',region_same (ht.trans_lt hy') b v hs']
  refine local_lift (compatible_line b o x y u v) (tame hx hy hu hv b)
    (ha.trans_le hs) w.size ?_ ?_
  · have ht : margin j ≤ margin N := Nat.mul_le_mul_left _ (span_mono hj)
    unfold view
    omega
  have hv' := limit_pos l
  have h₁ := mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le ha hs)
    (by positivity : 0 ≤ 2*(view N:ℝ)*limit l)
  rw [one_div,one_div] at h₁
  refine (h₁.trans w.error).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hk' := one_div_le_one_div_of_le (lengthR_pos k) (length_mono hk)
  rw [one_div,one_div] at hk'
  exact pow_le_pow_left₀ (inv_nonneg.mpr (lengthR_pos N).le) hk' _

end Glen
end Coarse
end Plaquette
