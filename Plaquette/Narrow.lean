module

public import Plaquette.Resonance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Integer Schur tests with a finer denominator around the crossing.
The rational lower endpoint of the shift works for every charge. -/
@[expose] public section
open Matrix
namespace Plaquette
namespace Local

def fineOff (b : Band) (c : ℤ) : Plane :=
  ⟨68284271 - b.ne*10000000 - c,0,0,10000000⟩

def fineGram (b : Band) (c d : ℤ) : ZForm b.size :=
  fun i j => 10000000*b.t i j + d*b.d i j +
    if j = i then b.weight i * (20000000*b.double i + (fineOff b c).c) else 0

def fineCheck (b : Band) (c : ℤ) :=
  allFin (fun i => decide (0 < b.weight i)) &&
    certify (fineGram b c 6173374) && certify (fineGram b c 6173375)

noncomputable section

def edgeGap : ℝ := 0.02566

theorem fine_vertex (b : Band) (c d : ℤ) (h : certify (fineGram b c d) = true) :
    b.lowerBound (fineOff b c) 2 ((d:ℝ)/10000000) := by
  refine scale_certified h (a := 10000000) (by norm_num) ?_
  intro i j
  simp only [asReal,fineGram,Band.raw,Plane.eval,fineOff]
  split <;> push_cast <;> ring

theorem fine_good {b : Band} {c : ℤ} (h : fineCheck b c = true) :
    b.good 2 tuned center.X center.Y ((c:ℝ)/10000000) := by
  simp only [fineCheck,Bool.and_eq_true,allFin_eq,decide_eq_true_eq] at h
  obtain ⟨t,ht,ht',he⟩ := interp tune.1 tune.2.1
  have hl := fine_vertex _ _ _ h.1.2
  have hh := fine_vertex _ _ _ h.2
  have hx : (1-t)*2+t*2 = 2 := by ring
  norm_num at hl hh
  have hm := Band.affine b _ ht ht' hl hh
  rw [hx] at hm
  norm_num at he
  rw [he] at hm
  apply hm.good (fun i => (h.1.1 i).le)
  simp only [Plane.eval,fineOff,center,off]
  push_cast
  linarith [root2.1]

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

theorem fineA : groupA.all (fun f => fineCheck f.b 256600) = true := by decide +kernel
theorem fineB : groupB.all (fun f => fineCheck f.b 256600) = true := by decide +kernel
theorem fineC : groupC.all (fun f => fineCheck f.b 256600) = true := by decide +kernel

theorem fine_all : ∀ f ∈ highFrames, f.b.good 2 tuned center.X center.Y edgeGap := by
  have hh : highFrames.all (fun f => fineCheck f.b 256600) = true := by
    rw [highFrames,List.all_append,List.all_append,fineA,fineB,fineC]
    rfl
  intro f hf
  have he := fine_good (List.all_eq_true.mp hh f hf)
  rw [show edgeGap = ((256600:ℤ):ℝ)/10000000 by norm_num [edgeGap]]
  exact he

theorem center_gap (x : Vec) :
    edgeGap * (x ⬝ᵥ x - x ⬝ᵥ project center x) ≤ x ⬝ᵥ (base center 2 tuned *ᵥ x) :=
  center_matches.at_gap (by norm_num [edgeGap]) (by norm_num [edgeGap]) fine_all x

end
end Local
end Plaquette
