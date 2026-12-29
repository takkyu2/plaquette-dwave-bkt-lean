module

public import Plaquette.Ray
import Mathlib.Tactic.Linarith

/-! Coverage by a binary subdivision tree. Cuts and all box endpoints
are expressed in units of 1/80. -/

@[expose] public section

namespace Plaquette
namespace Local

inductive Plan
  | u (at80 : ℤ) (l r : Plan)
  | d (at80 : ℤ) (l r : Plan)
  | leaf (s b : Trial)

def Plan.test (b : Band) : Plan → Box → Bool
  | .u h l r, q => l.test b {q with r := h} && r.test b {q with l := h}
  | .d h l r, q => l.test b {q with b := h} && r.test b {q with a := h}
  | .leaf i j, q =>
    decide (0 < i.s.den) && decide (0 < j.bnd.den) &&
    b.vertices (planeOff 3 11 i.s j.bnd) q

def fine : Plan :=
  .u 180
    (.u 150
      (.d 22 (.leaf ⟨152,200,215⟩ ⟨269,200,126⟩) (.leaf ⟨158,200,207⟩ ⟨269,200,126⟩))
      (.d 22 (.leaf ⟨143,200,218⟩ ⟨286,200,116⟩) (.leaf ⟨151,200,208⟩ ⟨286,200,116⟩)))
    (.d 22
      (.u 210
        (.leaf ⟨136,200,220⟩ ⟨303,200,106⟩)
        (.d 7
          (.u 225 (.leaf ⟨128,200,226⟩ ⟨316,200,100⟩)
            (.leaf ⟨124,200,228⟩ ⟨325,200,97⟩))
          (.leaf ⟨132,200,219⟩ ⟨321,200,99⟩)))
      (.leaf ⟨141,200,210⟩ ⟨312,200,102⟩))

def Band.passes (b : Band) : Bool :=
  allFin (fun i => decide (0 ≤ b.weight i)) &&
  (b.vertices (coarse b.ne) box || (decide (b.ne = 3) && fine.test b box))

variable {U d : ℝ} {l : Levels}

theorem Plan.sound (m : Plan) {b : Band} (hb : b.ne = 3)
    (hw : ∀ i, 0 ≤ b.weight i) (h : Matches l U d) {q : Box} (hr : q.has U d)
    (ht : m.test b q = true) : b.good U d l.X l.Y (11/1000) := by
  induction m generalizing q with
  | u k a c ha hc =>
    rw [test,Bool.and_eq_true] at ht
    rcases le_total U ((k:ℝ)/80) with hk|hk
    · exact ha (q := {q with r := k}) ⟨hr.1,hk,hr.2.2⟩ ht.1
    · exact hc (q := {q with l := k}) ⟨hk,hr.2⟩ ht.2
  | d k a c ha hc =>
    rw [test,Bool.and_eq_true] at ht
    rcases le_total d ((k:ℝ)/80) with hk|hk
    · exact ha (q := {q with b := k}) ⟨hr.1,hr.2.1,hr.2.2.1,hk⟩ ht.1
    · exact hc (q := {q with a := k}) ⟨hr.1,hr.2.1,hk,hr.2.2.2⟩ ht.2
  | leaf a c =>
    simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ht
    obtain ⟨⟨hp,hq⟩,ht⟩ := ht
    refine (b.at_box _ _ hr ht).good hw ?_
    rw [hb,plane_eval _ _ _ _ hp hq]
    norm_num [off]
    linarith [h.s_ray a hp,h.b_ray c hq]

theorem Band.sound (b : Band) (ht : b.passes = true) (h : Matches l U d) :
    b.good U d l.X l.Y (floorGap b.ne / 1000) := by
  simp only [passes,Bool.and_eq_true,Bool.or_eq_true,allFin_eq,decide_eq_true_eq] at ht
  rcases ht with ⟨hw,ht|⟨he,ht⟩⟩
  · exact (b.at_box _ _ h.parameters ht).good hw (h.coarse_eval b.ne)
  · rw [he,show floorGap 3 = 11 by decide,Int.cast_ofNat]
    exact fine.sound he hw h h.parameters ht

theorem Band.gap (b : Band) (ht : b.passes = true) (h : Matches l U d) :
    b.good U d l.X l.Y (11/1000) := by
  have hw : ∀ i, 0 ≤ b.weight i := by
    simp only [passes, Bool.and_eq_true, allFin_eq, decide_eq_true_eq] at ht
    exact ht.1
  exact b.good_mono U d l.X l.Y _ hw (b.sound ht h)
    (sub_le_sub_left (floor_min _) _)

end Local
end Plaquette
