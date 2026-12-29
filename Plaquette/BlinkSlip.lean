module

public import Plaquette.OpticSlip
public import Plaquette.OpticBin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! Uniform error of moving four distinct odd insertions to the end of a short interval. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open Matrix Tensor Plaquette.Lattice
open scoped Plaquette.Seven Matrix.Norms.L2Operator
namespace Optic
open Real
set_option synthInstance.maxSize 4096

namespace Blink
open Time Filter Topology Surface
variable {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
variable {H : Sq κ} {F : Fin 4 → Sq κ} {δ a r : ℝ}

theorem local_slip {D X : Sq κ} (hc : Commute (H-D) X) (hx : ‖X‖ ≤ 2)
    (hd : ‖D‖ ≤ 10000) (hu : δ ≤ 1/20000) :
    Slip H X δ (80000*δ) := by
  intro s hs hs'
  have hh : Commute (heat (H-D) s) X := (hc.smul_left _).exp_left
  have he := (Splice.flow H hs hd).error
  have hm := Estimate.insert H hx
  have ht := he.times hm
  have hv := hm.times he
  rw [add_zero,Matrix.sub_mul,hh.eq] at ht
  rw [zero_add,Matrix.mul_sub] at hv
  have h := ht.minus hv
  rw [sub_sub_sub_cancel_right] at h
  have hk : Real.exp (s*10000) ≤ 1 + 20000*s := by
    rw [← inv_inv (Real.exp _),inv_le_iff_one_le_mul₀ (by positivity),← Real.exp_neg]
    have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(s*10000)))
      (show 0 ≤ 1+20000*s by positivity)
    nlinarith only [h1,mul_nonneg hs (show 0 ≤ 1-20000*s by linarith only [hs',hu])]
  exact h.mono (by linarith only [hk,hs'])

theorem fields_slip {I E : Type} [DecidableEq I] [Fintype I] [DecidableEq E] [Fintype E]
    {G : Fabric κ I E} (A : G.Transfer) {g : ℝ} (hg : 0 ≤ g) (hi : g ≤ 1)
    (hu : δ ≤ 1/20000) (i : I) (q k b : Bool) :
    Slip (A.total g) (stem (G.site i) q k b) δ (80000*δ) := by
  apply local_slip (D:=G.localH i+A.incident g i) _ (stem_cost ..) _ hu
  · rw [← sub_sub]
    exact A.incident_off _ _ _
  exact (plus_cap (local_width G i) (cut_cost A hg i)).trans (by linarith only [hi])

def defect (H : Sq κ) (F : Fin 4 → Sq κ) (δ r : ℝ) (n : ℕ) (s : Fock (Fin 4)) :=
  heat H (n*(r*δ)) * scan H Fin.val F 0 r n s - scan H Fin.val F δ r n s

theorem difference (H : Sq κ) (F : Fin 4 → Sq κ) (δ r : ℝ) (n : ℕ) (s : Fock (Fin 4)) :
    defect H F δ r (n+1) s = heat H (r*δ) * defect H F δ r n s +
      r • ∑ i ∈ s, signAt Fin.val i s •
        ((heat H (r*δ+n*(r*δ)) * F i - F i * heat H (r*δ+n*(r*δ))) *
          scan H Fin.val F 0 r n (s.erase i) +
          F i * (heat H (r*δ) * defect H F δ r n (s.erase i))) := by
  rw [defect,scan_cons,scan_cons,mul_zero,heat_zero,one_mul,Nat.cast_succ,add_mul,one_mul,
    add_comm (_*(r*δ)),Matrix.mul_add,Matrix.mul_smul,Finset.mul_sum,add_sub_add_comm,
    ← smul_sub,← sum_sub_distrib]
  congr 1
  · rw [defect,Matrix.mul_sub,heat_add,Matrix.mul_assoc]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul,← smul_sub,one_mul,defect,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    heat_add]
  simp only [Matrix.mul_assoc]
  module


end Blink

end Optic
end Mol
end Plaquette
