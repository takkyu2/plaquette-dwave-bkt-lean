module

public import Plaquette.Narrow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! At the tuned point, every one-electron matrix element from either
member of the doublet to a state of energy less than 0.7 factors through
the two E harmonics. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Local
open Sparse Tensor

set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

def r4 : Fin 3 → Fin 3 → ℤ := ![![0,2,1],![-3,1,2],![-3,-1,1]]
def r5 : Fin 3 → Fin 3 → ℤ := ![![0,-2,-1],![-3,-1,-2],![-3,1,-1]]
def r6 : Fin 3 → Fin 2 → ℤ := ![![3,0],![3,-3],![0,-3]]

theorem r4_ok : represents false false kπ sc f54 r4 = true := by decide +kernel
theorem r5_ok : represents false true kπ sc f28 r5 = true := by decide +kernel
theorem r6_ok : represents true false k0 bc f30 r6 = true := by decide +kernel
theorem r7_ok : represents true true k0 bc f56 r6 = true := by decide +kernel

def quietBlock (f : Frame) := f.interAll && fineCheck f.b 7000000

theorem quiet54 : quietBlock f54 = true := by decide +kernel
theorem quiet28 : quietBlock f28 = true := by decide +kernel
theorem quiet30 : quietBlock f30 = true := by decide +kernel
theorem quiet56 : quietBlock f56 = true := by decide +kernel

abbrev exactH := base center 2 tuned
theorem exactSym : exactH.IsSymm := sym _ _ _

variable {e : ℝ} {x : Vec}

theorem quiet_zero {f : Frame} (hf : quietBlock f = true) (he : exactH *ᵥ x = e • x)
    (hp : e < 0.7) (i : Fin f.b.size) : f.transform (readV x) i = 0 := by
  rw [quietBlock,Bool.and_eq_true] at hf
  have hw : ∀ i, 0 < f.b.weight i := by
    have h := hf.2
    simp only [fineCheck,Bool.and_eq_true,allFin_eq,decide_eq_true_eq] at h
    exact h.1.1
  have hn : 0 < (f.b.weight i:ℝ) := by exact_mod_cast hw i
  exact (mul_eq_zero.mp (f.vanish hf.1 (fun j => (hw j).le)
    (fine_good hf.2) he (by norm_num; linarith) i)).resolve_left hn.ne'

theorem component_zero {t s : Bool} {q : Wave} {v : Fin 3 → Rw} {f : Frame}
    {m : Fin 3 → Fin f.b.size → ℤ} (hm : represents t s q v f m = true)
    (hf : quietBlock f = true) (he : exactH *ᵥ x = e • x)
    (hp : e < 0.7) (a c : ℝ) :
    component q (emit t x (combine v a c) s) = 0 := by
  rw [represented hm]
  simp [quiet_zero hf he hp]

theorem s_harmonics (he : exactH *ᵥ x = e • x) (hp : e < 0.7) (s : Bool) :
    component k0 (S center x s) = 0 ∧ component kπ (S center x s) = 0 := by
  refine ⟨center_matches.k0 he (by unfold peak; linarith) s,?_⟩
  rw [S,sUnit,emit_scale,sVec]
  cases s
  · rw [component_zero r4_ok quiet54 he hp,mul_zero]
  · rw [component_zero r5_ok quiet28 he hp,mul_zero]

theorem b_harmonics (he : exactH *ᵥ x = e • x) (hp : e < 0.7) (s : Bool) :
    component k0 (B center x s) = 0 ∧ component kπ (B center x s) = 0 := by
  refine ⟨?_,center_matches.kπ he (by unfold peak; linarith) s⟩
  rw [B,bUnit,emit_scale,bVec]
  cases s
  · rw [component_zero r6_ok quiet30 he hp,mul_zero]
  · rw [component_zero r7_ok quiet56 he hp,mul_zero]

theorem ground_or_above (i : Fock Orb) (hi : level exactSym i < edgeGap) :
    level exactSym i = 0 := by
  let y := mode exactSym i
  let c := level exactSym i
  have he : exactH *ᵥ y = c • y := mode_eigen exactSym i
  by_contra h
  have h0 (z : Vec) (hz : exactH *ᵥ z = 0) : z ⬝ᵥ y = 0 := by
    have hm := switch _ exactSym z y
    rw [hz,he,dotProduct_smul,smul_eq_mul,zero_dotProduct] at hm
    exact (mul_eq_zero.mp hm.symm).resolve_left h
  have hg := center_gap y
  rw [← exactH,he,dotProduct_smul,smul_eq_mul,projection_dot,h0 _ center_matches.s_zero,
    h0 _ center_matches.b_zero,show y ⬝ᵥ y = 1 from mode_norm _ _] at hg
  exact hi.not_ge (by simpa [c] using hg)

end Local
end Plaquette
