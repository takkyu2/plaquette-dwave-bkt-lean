module

public import Plaquette.Margin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Exact factorization of the cost of the input and of the heat factor on separated supports. The two ranges refer to different scales. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}


variable {a b c d : ℕ} {X Y : Label n} {f g : Face n} {I J : Flow n} {C : Op n}

theorem local_along (n : ℕ) (i : Bool) : Localized 1 (along n i) := by
  intro o r f hv x hx
  have hr := (R_step (x-o) i).2
  have he : f (x+step i) = 0 :=
    hv _ (by rw [show x+step i-o=x-o+step i by abel]; omega)
  rw [along_at,he,hv x (by omega),sub_zero]

theorem local_back (n : ℕ) (i : Bool) : Localized 1 (along n i)ᵀ := by
  intro o r f hv x hx
  have hr := (R_step (x-step i-o) i).1
  rw [show x-step i-o+step i=x-o by abel] at hr
  rw [back_at,hv _ (by omega),hv _ (by omega),sub_zero]

theorem Reaches.curl (h : Reaches X a I) : Lives X (a+1) (curl I) :=
  ((h _).act (local_along ..)).sub ((h _).act (local_along ..))

theorem Lives.rot (h : Lives X a f) : Reaches X (a+1) (rot f) := by
  intro i
  cases i
  · simpa [Height.rot] using ((h.act (local_back _ true)).smul (-1))
  simpa [Height.rot] using h.act (local_back _ false)

theorem Reaches.add (h : Reaches X a I) (k : Reaches X a J) : Reaches X a (I+J) :=
  fun i => (h i).add (k i)

theorem Reaches.unspent (h : Reaches X a I) (hc : Localized c C) :
    Reaches X (a+1+c+1) (unspent C I) :=
  fun i => ((h i).mono (by omega) (Finset.Subset.refl _)).sub ((h.curl.act hc).rot i)

theorem Reaches.zero (h : Reaches X a I) (k : Reaches Y b J) (hd : Far d X Y)
    (he : a+b ≤ d) : edge I J = 0 :=
  sum_eq_zero fun i _ => (h i).dot (k i) hd he

theorem Far.credit (h : Reaches X a I) (k : Reaches Y b J) (hd : Far d X Y)
    (hc : Localized c C) (hs : C.IsSymm) (he : a+b+c+2 ≤ d) :
    credit C (I+J) = credit C I * credit C J :=
  credit_split hs (h.zero (k.unspent hc) hd (by omega))

theorem Far.heat (h : Reaches X a I) (k : Reaches Y b J)
    (hf : Lives X a f) (hg : Lives Y b g) (hd : Far d X Y)
    (hc : Localized c C) (hs : C.IsSymm) (he : a+b+c+2 ≤ d) :
    heat C (curl (I+J)) (f+g) = heat C (curl I) f * heat C (curl J) g := by
  rw [curl_add]
  exact heat_factor hs ⟨h.curl.bil k.curl hd hc (by omega),h.curl.bil hg hd hc (by omega),
    hf.bil k.curl hd hc (by omega),hf.bil hg hd hc (by omega)⟩

end Height
end Plaquette
