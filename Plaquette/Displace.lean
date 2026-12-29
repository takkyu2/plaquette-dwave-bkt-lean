module

public import Plaquette.ReadRun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Local field translations multiply each frequency by a character. No positivity or charge quantization is used here. -/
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

variable {s h b r M N : ℝ} {I : Flow n} {f g φ ψ : Face n} {U : Test.Z n}
    {T : Tagged n → ℂ} {z : Tagged n}


def character (ψ : Face n) (z : Tagged n) := Complex.exp (pairWith ψ z.2)

theorem character_add (ψ : Face n) (z w : Tagged n) :
    character ψ (z+w) = character ψ z * character ψ w := by
  simp only [character,pairWith,Prod.snd_add,Pi.add_apply,add_mul,sum_add_distrib,
    Complex.exp_add]

theorem character_regular (ψ : Face n) : Regular (character ψ) :=
  fun _ x => (pair_regular ψ x).cexp

def shiftBy (ψ : Face n) : Packet n →ₐ[ℂ] Packet n :=
  AlgHom.ofLinearMap (diagon (character ψ)) (by
    rw [← mon_zero n,diagon_unit]
    simp [character,pairWith]) (by
    intro P Q
    induction P using packet_induction with
    | add _ _ hu hv => rw [add_mul,map_add,map_add,add_mul,hu,hv]
    | scale _ _ hu => rw [smul_mul_assoc,map_smul,map_smul,smul_mul_assoc,hu]
    | atom z =>
      induction Q using packet_induction with
      | add _ _ hu hv => rw [mul_add,map_add,map_add,mul_add,hu,hv]
      | scale _ _ hu => rw [mul_smul_comm,map_smul,map_smul,mul_smul_comm,hu]
      | atom w =>
        rw [mon_mul,diagon_unit,diagon_unit,diagon_unit,character_add,smul_mul_assoc,
          mul_smul_comm,mon_mul,smul_smul])

theorem shift_atom (ψ : Face n) (z : Tagged n) :
    shiftBy ψ (mon z) = character ψ z • mon z := diagon_unit ..

theorem shift_act (ψ : Face n) (P : Packet n) (T : Tagged n → ℂ) :
    act (shiftBy ψ P) T = act P (fun z => character ψ z * T z) :=
  diagon_test ..

theorem shift_roll (ψ : Face n) (j k : ℕ) (P : Packet n) :
    roll j k (shiftBy ψ P) = shiftBy ψ (roll j k P) := by
  unfold roll
  induction P using packet_induction with
  | add _ _ hu hv => rw [map_add,map_add,map_add,map_add,hu,hv]
  | scale _ _ hu => rw [map_smul,map_smul,map_smul,map_smul,hu]
  | atom z => rw [shift_atom,evolve_unit,map_smul,map_smul,shift_atom,evolve_unit,smul_comm]

end Coarse
end Plaquette
