module

public import Plaquette.JetBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A concrete compactly supported probe for any local linear combination of first and second differences. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}

variable {X Y : Label n} {a b k m j : ℕ} {r s p q : ℝ} {f g : Face n}

def Feasible (X : Label n) (a j : ℕ) (f : Face n) (p : ℝ) :=
  ∃ I : Flow n, curl I = f ∧ Reaches X a I ∧ Measured j I p

theorem Feasible.add (h : Feasible X a j f p) (k : Feasible X a j g q) :
    Feasible X a j (f+g) (p+q) := by
  obtain ⟨I,rfl,hI,hi⟩ := h
  obtain ⟨J,rfl,hJ,hj⟩ := k
  exact ⟨I+J,curl_add ..,hI.add hJ,hi.add hj⟩

theorem Feasible.smul (h : Feasible X a j f p) (t : ℝ) : Feasible X a j (t • f) (|t| *p) := by
  obtain ⟨I,rfl,hI,hi⟩ := h
  exact ⟨t • I,curl_smul ..,fun i => (hI i).smul t,hi.smul _⟩

theorem Feasible.mono (h : Feasible X a j f p) (ha : a ≤ b) (he : p ≤ q) :
    Feasible X b j f q := by
  obtain ⟨I,rfl,hI,hi⟩ := h
  exact ⟨I,rfl,fun i => (hI i).mono ha (Finset.Subset.refl _),hi.mono he⟩

theorem Feasible.empty (X : Label n) (a j : ℕ) : Feasible X a j 0 0 :=
  ⟨0,by simp [curl],fun _ _ hx => absurd rfl hx,Measured.empty ..⟩

theorem basic_feasible (i : Bool) (hf : Lives X (a+1) f) (hp : 0 ≤ p)
    (hb : f ⬝ᵥ (smooth n j *ᵥ f) ≤ 4096*p^2) :
    Feasible X (a+1+1+12*spanR j+1) j (along n i *ᵥ f) p :=
  ⟨probe j (primitive i f),(curl_probe ..).trans (curl_primitive ..),
    probe_support (primitive_support hf i) j, hp,(primitive_cost j i f).trans hb⟩

theorem AtScale.test (h : AtScale X a (spanR j:ℝ) 1 f p) (hr : spanR j ≤ side n) :
    Feasible X (a+1+1+12*spanR j+1) j f p := by
  induction h with
  | null => exact Feasible.empty ..
  | atom hx is hl hu =>
    cases is with
    | nil => simp at hl
    | cons i is =>
      cases is with
      | nil =>
        rw [List.length_cons,List.length_nil,zero_add,pow_one]
        exact basic_feasible i (hx.unit.mono (by omega) (Finset.Subset.refl _))
          (by positivity) (unit_value hr _)
      | cons t is =>
        cases is with
        | nil => exact basic_feasible i (hx.unit.act (local_along _ t)) (by positivity)
                    (step_value hr _ t)
        | cons => simp at hu
  | add _ _ ih ik => exact ih.add ik
  | mul _ t ih => exact ih.smul t
  | raise _ he ih => exact ih.mono le_rfl he

theorem AtScale.probe_of (h : AtScale X a r 1 f p) (hr : 0 < r) (hs : r ≤ spanR j)
    (hL : spanR j ≤ side n) :
    Feasible X (a+15*spanR j) j f (r/(spanR j:ℝ)*p) := by
  have hp := span_pos j
  have hh := (h.change hr hs).test hL
  rw [pow_one] at hh
  exact hh.mono (by omega) le_rfl

end Height
end Plaquette
