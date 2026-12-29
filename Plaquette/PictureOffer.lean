module

public import Plaquette.PictureTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Covariance of the isolated scalar and the allocated terms. The running coefficient is real. -/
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


namespace Picture
variable (e : Picture n)

theorem stripe_go (j : ℕ) (t : ℝ) (X : Label n) :
    stripe j t (e.label X) = e.send (stripe j t X) := by
  unfold stripe singleSite
  rw [← Equiv.sum_comp e.site,map_sum]
  refine sum_congr rfl fun o _ => ?_
  simp only [← e.point,e.label.injective.eq_iff,apply_ite e.send,mode,e.send_smul,
    e.send_marginal,e.real,map_zero]

theorem share_go (X : Label n) : share (e.label X) = e.value (share X) := by
  rw [share,share,show (e.label X).card=X.card from card_map _, map_inv₀,map_natCast]

theorem source (k : ℕ) (t : ℝ) (hc : e.Carries j F) : e.Carries j (basic j k F t).source := by
  intro X hx
  simp only [basic,family,Pi.add_apply,hc X hx,e.stripe_go,map_add]

theorem cash (k : ℕ) (t : ℝ) (hc : e.Carries j F) (hx : X ∈ labels n j) :
    (basic j k F t).cash j (e.label X) = e.value ((basic j k F t).cash j X) := by
  have h₀ : family j F t (e.label X) = e.send (family j F t X) := e.source k t hc X hx
  simp only [Plan.cash,basic,e.weight,h₀,apply_ite e.value,map_zero,e.move,e.clear_value]

def Supported (j : ℕ) (F : Batch n) := ∀ X ∈ labels n j, On X (margin j+2) (F X)

theorem give (k : ℕ) (t : ℝ) (hc : e.Carries j F) (ha : 1000*spanR j < side n)
    (hp : Supported j F) (hx : X ∈ labels n j) (o : Site n) :
    funded j (basic j k F t).give (e.label X) (e.site o) =
    e.send (funded j (basic j k F t).give X o) := by
  by_cases hv : valid j X o
  · have ht : On X (margin j+2) (roll j k (F X)) := (hp _ hx).diagonal _
    have hi := e.send_project (small_of_tiles hv.1 hv.2) ha ht
    simp only [funded,e.eligible,hv,ite_true,basic,alloc,hc _ hx,e.move,e.stripe_go,
      e.share_go,e.send_smul,map_add,hi]
  simp [funded,e.eligible,hv]

theorem left (k : ℕ) (t : ℝ) (hc : e.Carries j F) (ha : 1000*spanR j < side n)
    (hp : Supported j F) : e.Carries j ((basic j k F t).left j k) := by
  intro X hx
  rw [Plan.left,Plan.left,e.cash k t hc hx,e.source k t hc X hx,e.move,
    ← Equiv.sum_comp e.site,map_sub,map_sub,e.send_smul,map_one,map_sum]
  exact congrArg (_ - ·) (sum_congr rfl fun o _ => e.give k t hc ha hp hx o)

end Picture

end Coarse
end Plaquette
