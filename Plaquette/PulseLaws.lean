module

public import Plaquette.PulseScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Locality and exact algebraic properties of the centered packets. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Test
open Height

variable {n : ℕ} {X Y : Label n} {a j k : ℕ} {s h M N : ℝ} {z w : Tagged n}
variable {m l : ℤ} {I J : Flow n} {η ξ : Face n} {p q u v : ℝ}
variable {o : Site n} {b : ℝ} {T : Tagged n → ℂ}


variable {U : Z n} {P Q : Packet n}

theorem On.sub (p : On X a P) (q : On X a Q) : On X a (P-Q) := by
  simpa [sub_eq_add_neg] using p.add (q.scale (-1))

theorem Balanced.sub (p : Balanced P) (q : Balanced Q) : Balanced (P-Q) := by
  simpa [sub_eq_add_neg] using p.add (q.scale (-1))

theorem Bound.sub (p : Bound s h j X P M) (q : Bound s h j X Q N) :
    Bound s h j X (P-Q) (M+N) := by
  simpa [sub_eq_add_neg] using p.add (q.scale (-1))

theorem UnitMode.inside (u : UnitMode o U) : On {o} 3 (pulse U) := by
  obtain ⟨x,rfl,he⟩ := u
  have hx := (he 0).locality
  have hn : Lives {o} 3 (-x) := by simpa using hx.smul (-1)
  have hy : Lives {o} 3 0 := fun _ h => absurd rfl h
  rw [pulse,← pack_neg,neg_zero]
  exact (((On.single 0 hx hy).add (.single 0 hn hy)).scale _).sub (.unit _ _)

theorem mode_sub (o : Site n) (i t : Bool) : UnitMode o (basis o i - basis o t) := by
  refine ⟨central o i - central o t,by rw [basis,basis,← pack_sub,sub_zero],fun j => ?_⟩
  rw [show 2/lengthR j=(lengthR j)⁻¹+(lengthR j)⁻¹ by ring]
  exact (central_size _ o i).sub (central_size _ o t)

theorem pulse_fixed (U : Z n) : fixed (pulse U) = 0 := by
  rw [fixed,act_pulse]
  simp [clear]; norm_num

theorem act_curve (T : Tagged n → ℂ) (U V : Z n) :
    curve (neutralPart T) (U+V) - curve (neutralPart T) U - curve (neutralPart T) V =
      (1/2:ℂ) * (curve (neutralPart T) (U+V) - curve (neutralPart T) (U-V)) := by
  simp only [curve,map_add,map_sub,_root_.add_apply,_root_.sub_apply]
  ring

def cross (o : Site n) : Packet n :=
  (1/2:ℂ) • (pulse (basis o false + basis o true) - pulse (basis o false - basis o true))

def project (P : Packet n) (o : Site n) : Packet n :=
  amplitude P o false false • pulse (basis o false) +
  amplitude P o true true • pulse (basis o true) +
  amplitude P o false true • cross o

theorem project_on (P : Packet n) (o : Site n) : On {o} 3 (project P o) :=
  (((mode_basis o _).inside.scale _).add ((mode_basis o _).inside.scale _)).add
    ((((mode_add o _ _).inside.sub (mode_sub o _ _).inside).scale _).scale _)

theorem project_bal (P : Packet n) (o : Site n) : Balanced (project P o) :=
  (((pulse_bal _).scale _).add ((pulse_bal _).scale _)).add
    ((((pulse_bal _).sub (pulse_bal _)).scale _).scale _)
end Test
end Plaquette
