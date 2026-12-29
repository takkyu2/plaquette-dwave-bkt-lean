module

public import Plaquette.Source
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Project the four single-electron orbitals against an arbitrary
test ket. The integer checks below certify identities of whole vectors,
so they work simultaneously for all test kets and all couplings. -/

@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Local
open Sparse Tensor

abbrev Wave := Fin 4 → ℤ

def k0 : Wave := ![1,1,1,1]
def kπ : Wave := ![1,-1,1,-1]
def kE (a : Bool) : Wave := if a then ![0,1,0,-1] else ![1,0,-1,0]

def component (q : Wave) (v : Fin 4 → ℝ) := ∑ i, (q i:ℝ) * v i

theorem waves (v w : Fin 4 → ℝ) :
    ∑ i, v i * w i = (component k0 v * component k0 w +
      component kπ v * component kπ w)/4 +
      (component (kE false) v * component (kE false) w +
       component (kE true) v * component (kE true) w)/2 := by
  simp [component,k0,kπ,kE,Fin.sum_univ_succ]
  ring

def act1 (take : Bool) (i : Orb) : Op Orb := if take then (C i)ᵀ else C i
def tRule (take : Bool) (i : Orb) := if take then up i else down i

theorem trule_mat (t : Bool) (i : Orb) : (tRule t i).mat = (act1 t i)ᵀ := by
  cases t
  · rfl
  · simp [tRule,act1,C,up]

def send (t : Bool) (i : Orb) (v : Rw) := subst v (tRule t i).row

theorem send_eq (t : Bool) (i : Orb) (v : Rw) :
    ket (send t i v) = act1 t i *ᵥ ket v := by
  apply ext_dot
  intro z
  rw [send,← ket_step,trule_mat,dotProduct_mulVec,vecMul_transpose]

def emit (t : Bool) (x y : Vec) (s : Bool) (i : Fin 4) :=
  x ⬝ᵥ (act1 t (slot i s) *ᵥ y)

def transmit (t : Bool) (s : Bool) (q : Wave) (v : Rw) : Rw :=
  collect fun i => lin (send t (slot i s) v) (q i)

theorem transmit_eq (t s : Bool) (q : Wave) (v : Rw) (x : Vec) :
    component q (emit t x (ket v) s) = run (transmit t s q v) (readV x) := by
  rw [transmit,run_collect,component]
  refine sum_congr rfl fun i _ => ?_
  rw [run_lin,← ket_dot,send_eq,dotProduct_comm,emit]

theorem transmit_tri (t s : Bool) (q : Wave) (v : Fin 3 → Rw) (a c : ℝ) (x : Vec) :
    component q (emit t x (combine v a c) s) =
      a * run (transmit t s q (v 0)) (readV x) +
        run (transmit t s q (v 1)) (readV x) +
      c * run (transmit t s q (v 2)) (readV x) := by
  simp only [← transmit_eq,component,emit,combine,mulVec_add,mulVec_smul,
    dotProduct_add,dotProduct_smul,smul_eq_mul,Finset.mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem emit_scale (t : Bool) (x y : Vec) (a : ℝ) (s : Bool) (q : Wave) :
    component q (emit t x (a • y) s) = a * component q (emit t x y s) := by
  simp only [component,emit,mulVec_smul,dotProduct_smul,smul_eq_mul,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

def S (l : Levels) (x : Vec) := emit false x (sUnit l)
def B (l : Levels) (x : Vec) := emit true x (bUnit l)

def represents (t s : Bool) (q : Wave) (v : Fin 3 → Rw) (f : Frame)
    (m : Fin 3 → Fin f.b.size → ℤ) : Bool :=
  allFin fun i => check (scale 3 (transmit t s q (v i))) (f.expand (m i))

theorem represented {t s : Bool} {q : Wave} {v : Fin 3 → Rw} {f : Frame}
    {m : Fin 3 → Fin f.b.size → ℤ} (h : represents t s q v f m = true)
    (a c : ℝ) (x : Vec) :
    let z := f.transform (readV x)
    component q (emit t x (combine v a c) s) =
      (a * (∑ i, (m 0 i:ℝ) * z i) + (∑ i, (m 1 i:ℝ) * z i) +
        c * (∑ i, (m 2 i:ℝ) * z i))/3 := by
  dsimp only
  have e (j : Fin 3) := run_check ((allFin_eq _).mp h j) (readV x)
  simp only [run_scale,Int.cast_ofNat,Frame.run_expand] at e
  rw [transmit_tri,← e 0,← e 1,← e 2]
  ring

def peak : ℝ := 21/10

def Band.fast (b : Band) : Bool :=
  decide (b.ne = 3) && allFin (fun i => decide (0 < b.weight i)) &&
    b.vertices (planeOff 3 2100 xBottom yBottom) box

theorem Band.fast_good {b : Band} {l : Levels} {U d : ℝ}
    (ht : b.fast = true) (h : Matches l U d) : b.good U d l.X l.Y peak := by
  simp only [Band.fast,Bool.and_eq_true,allFin_eq,decide_eq_true_eq] at ht
  refine (b.at_box _ _ h.parameters ht.2).good (fun i => (ht.1.2 i).le) ?_
  rw [ht.1.1,plane_eval _ _ _ _ (by decide) (by decide)]
  norm_num [off,peak]
  linarith [h.X_bottom,h.Y_bottom]

def Frame.fast (f : Frame) : Bool := f.interAll && f.b.fast

theorem Frame.fast_zero {f : Frame} {l : Levels} {U d e : ℝ} {x : Vec}
    (hf : f.fast = true) (h : Matches l U d) (he : base l U d *ᵥ x = e • x)
    (hp : e < peak) (i : Fin f.b.size) : f.transform (readV x) i = 0 := by
  rw [fast,Bool.and_eq_true] at hf
  have hw : ∀ i, 0 < f.b.weight i := by
    simp only [Band.fast,Bool.and_eq_true,allFin_eq,decide_eq_true_eq] at hf
    exact hf.2.1.2
  have hn : 0 < (f.b.weight i:ℝ) := by exact_mod_cast hw i
  exact (mul_eq_zero.mp (f.vanish hf.1 (fun j => (hw j).le)
    (Band.fast_good hf.2 h) he hp i)).resolve_left hn.ne'

theorem represented_zero {t s : Bool} {q : Wave} {v : Fin 3 → Rw} {f : Frame}
    {m : Fin 3 → Fin f.b.size → ℤ} (hm : represents t s q v f m = true)
    (hf : f.fast = true) {l : Levels} {U d e : ℝ} {x : Vec}
    (h : Matches l U d) (he : base l U d *ᵥ x = e • x) (hp : e < peak) (a c : ℝ) :
    component q (emit t x (combine v a c) s) = 0 := by
  rw [represented hm]
  simp [Frame.fast_zero hf h he hp]

end Local
end Plaquette
