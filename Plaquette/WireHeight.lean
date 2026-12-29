module

public import Plaquette.IntHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The rotated integer height gives precisely the kernel of the divergence and both seam periods. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}

open Harmonic

def cycleJ (k : Pinned n) : Current n := fun e =>
  if e.2 then k.val (e.1-step false) - k.val e.1 else k.val e.1 - k.val (e.1-step true)

theorem cycle_act (k : Pinned n) : realJ (cycleJ k) = rot (castH k) := by
  funext a x
  cases a <;> simp [realJ,cycleJ,castH,rot,back_at]

theorem castH_zero (h : Pinned n) : castH h 0 = 0 := by simp [castH,h.property]

theorem cycles_distinct : Function.Injective (cycleJ (n:=n)) := by
  intro h k he
  have h₀ : rot (castH h - castH k) = 0 := by
    rw [rot_sub,← cycle_act,← cycle_act,he,sub_self]
  have hh := congrArg curl h₀
  rw [curl_rot] at hh
  have heq := harmonic (show lap n *ᵥ (castH h - castH k) = 0 by simpa [curl] using hh)
  have ha := congrFun heq 0
  rw [Pi.sub_apply,castH_zero,castH_zero,sub_zero,Pi.smul_apply,Pi.one_apply,smul_eq_mul,
    mul_one] at ha
  rw [← ha,zero_smul,sub_eq_zero] at heq
  apply Subtype.ext
  funext x
  exact_mod_cast (show (h.val x:ℝ) = k.val x from congrFun heq x)

theorem realJ_sub (j k : Current n) : realJ (j-k) = realJ j - realJ k := by
  funext a x; simp [realJ]

theorem realJ_add (j k : Current n) : realJ (j+k) = realJ j + realJ k := by
  funext a x; simp [realJ]

theorem realJ_inj : Function.Injective (realJ (n:=n)) := by
  intro j k h
  funext e
  exact_mod_cast (show (j e:ℝ) = k e from congrFun (congrFun h e.2) e.1)

theorem exact_cycle (J : Flow n) (h : Whole J)
    (hd : net J = 0) (hc : ∀ a, flux J a = 0) : ∃ k : Pinned n, realJ (cycleJ k) = J := by
  have he : rot (lift J) = J := by
    have he' := decompose J
    have hu : driver J = 0 := by rw [driver,hd,mulVec_zero]
    have hk : constant n (flux J) = 0 := by funext i x; simp [constant,hc]
    have hv : slope (driver J) = 0 := by funext i; simp [slope,hu]
    rw [hv,hk,zero_add,add_zero] at he'
    exact he'.symm
  obtain ⟨k,hk⟩ := recover_height (f:=lift J) (by rw [he]; exact h)
  exact ⟨k,by rw [cycle_act,hk,he]⟩

theorem flux_sub (J K : Flow n) (i : Bool) :
    flux (J-K) i = flux J i - flux K i := by rw [flux,component_sub,sub_div]; rfl

theorem identical (j k : Current n) (hd : net (realJ j) = net (realJ k)) :
    dir j = dir k ↔ flux (realJ j) = flux (realJ k) := by
  rw [funext_iff,funext_iff (f:=flux (realJ j))]
  apply forall_congr'
  intro i
  rw [chart_eq,chart_eq,out_as_net,out_as_net,hd,sub_left_inj,Int.cast_inj]
  rfl

theorem rotation_kernel (j k : Current n) :
    net (realJ j) = net (realJ k) ∧ dir j = dir k ↔
      ∃ h : Pinned n, j = k + cycleJ h := by
  constructor
  · rintro ⟨hd,hw⟩
    have he := (identical j k hd).mp hw
    obtain ⟨h,hh⟩ := exact_cycle (realJ j-realJ k) ((whole_real j).sub (whole_real k))
      (by rw [net_sub,hd,sub_self]) (fun i => by rw [flux_sub,he,sub_self])
    rw [← realJ_sub] at hh
    exact ⟨h,by rw [realJ_inj hh,add_sub_cancel]⟩
  rintro ⟨h,rfl⟩
  have he : realJ (k+cycleJ h)-realJ k = rot (castH h) := by
    rw [realJ_add,cycle_act,add_sub_cancel_left]
  have hd : net (realJ (k+cycleJ h)) = net (realJ k) := by
    rw [← sub_eq_zero,← net_sub,he,net_rot]
  refine ⟨hd,(identical _ _ hd).mpr ?_⟩
  funext i
  rw [← sub_eq_zero,← flux_sub,he,flux,rot_mass,zero_div]

end Height
end Plaquette
