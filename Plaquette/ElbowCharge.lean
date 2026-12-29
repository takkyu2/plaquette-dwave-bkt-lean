module

public import Plaquette.ElbowShift
public import Plaquette.StemFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The two ends of an elbow carry opposite pair charges. The offset in electronic winding is uniformly bounded. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Elbow
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {A B S T : Part n} {u v j : Current n}
variable {p q : Mark n} {P Q : Group n} {l : Form}
variable {F : Family n}

def start (l : Form) (p : Mark n) :=
  if sign p.1 then first l p else last l p
def stop (l : Form) (p : Mark n) :=
  if sign p.1 then last l p else first l p

theorem ray_balance (D : ℕ) (p : Stem.Mark n) (z : Site n) :
    balance (Stem.jump D p) z = Veil.ray (pole p) (terminal D p) z * Stem.charge (sign p) := by
  rw [Stem.jump_balance,← still D p]
  cases h : p.2.1 <;> cases e : p.2.2 <;>
    simp [Veil.ray,stationary,terminal,sign,Stem.charge,h,e] <;> ring

theorem travel (l : Form) (p : Mark n) : Source (start l p) (stop l p) (jump l p) := by
  ext z
  rw [net_eq,jump,balance_add,ray_balance,ray_balance,Pi.smul_apply,smul_eq_mul,source_eq]
  have h₀ : pole (other l p) = pole p.1 := root ..
  have h₁ : sign (other l p) = !sign p.1 := branch_sign ..
  rw [h₀,h₁]
  cases h : sign p.1 <;> simp [start,stop,first,last,h,Veil.ray,Stem.charge] <;> ring

theorem count (n : ℕ) : Fintype.card (Mark n) = 16*side n^2 := by
  unfold Mark Stem.Mark
  rw [Fintype.card_prod,Fintype.card_prod,card_bond,Fintype.card_prod,Fintype.card_bool]
  ring

theorem small_jump (l : Form) (p : Mark n) (h : 2*l.length ≤ side n) :
    ∃ w, dir (jump l p) = twice w ∧ ∀ c, |(w c:ℝ)| ≤ 2 := by
  unfold Form.length at h
  obtain ⟨r,hr,hr'⟩ := Stem.jump_flux p.1 (D:=l.left) (by omega)
  obtain ⟨s,hs,hs'⟩ := Stem.jump_flux (other l p) (D:=l.right) (by omega)
  refine ⟨r+s,?_,fun c => ?_⟩
  · rw [jump,dir_add,hr,hs]
    ext
    simp [twice,mul_add]
  rw [Pi.add_apply,Int.cast_add]
  exact (abs_add_le ..).trans (by linarith [hr' c,hs' c])

end Elbow
end Plaquette
