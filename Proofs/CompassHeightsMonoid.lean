import Proofs.CompassHeightsCollision

/-! Strip common ends of a shortest collision and compare its square. -/
namespace Burau4.Compass.Heights
open Polynomial Matrix
noncomputable section

open Pivot

private theorem trim {u v : List Bool} (hne : u ≠ v) (he : positive u = positive v)
    (hm : ∀ a b, a ≠ b → positive a = positive b → u.length+v.length ≤ a.length+b.length) :
    ∃ d l r, u = d::l ∧ v = (!d)::r ∧ u.getLast? ≠ v.getLast? := by
  have hu : u ≠ [] := by
    rintro rfl
    exact positive_ne (Ne.symm hne) he.symm
  have hv : v ≠ [] := by
    rintro rfl
    exact positive_ne hne he
  have hl : u.getLast? ≠ v.getLast? := by
    intro hh
    rw [List.getLast?_eq_some_getLast hu,List.getLast?_eq_some_getLast hv,Option.some.injEq] at hh
    have hu' := List.dropLast_append_getLast hu
    have hv' := List.dropLast_append_getLast hv
    rw [hh] at hu'
    have hz : u.dropLast ≠ v.dropLast :=
      fun h => hne (hu'.symm.trans ((congrArg (· ++ [v.getLast hv]) h).trans hv'))
    have ht := congrArg positive hu'
    have hs := congrArg positive hv'
    rw [positive_append,he,← hs,positive_append,mul_left_inj] at ht
    have := hm _ _ hz ht
    simp at this
    have := List.length_pos_iff.mpr hu
    omega
  obtain ⟨d,l,rfl⟩ := List.exists_cons_of_ne_nil hu
  obtain ⟨e,r,rfl⟩ := List.exists_cons_of_ne_nil hv
  have hd : d ≠ e := by
    rintro rfl
    rw [positive_cons,positive_cons,mul_right_inj] at he
    have := hm l r (by intro h; exact hne (by rw [h])) he
    simp at this
    omega
  exact ⟨d,l,r,rfl,by rw [show (!d) = e by cases d <;> cases e <;> first | rfl | contradiction],hl⟩

private theorem twice {d : Bool} {l r : List Bool}
    (he : positive (d::l) = positive ((!d)::r)) (hl : (d::l).getLast? ≠ ((!d)::r).getLast?) :
    ∃ v u, positive (d :: v ++ [d]) = positive ((!d) :: u ++ [!d]) := by
  let a := d::l
  let b := (!d)::r
  have ha := List.dropLast_append_getLast (l := a) (by simp [a])
  have hb := List.dropLast_append_getLast (l := b) (by simp [b])
  have pair : ∃ x y, positive (x++[d]) = positive (y++[!d]) := by
    have hc : a.getLast (by simp [a]) ≠ b.getLast (by simp [b]) := by
      change a.getLast? ≠ b.getLast? at hl
      rwa [List.getLast?_eq_some_getLast (show a ≠ [] by simp [a]),
        List.getLast?_eq_some_getLast (show b ≠ [] by simp [b]),ne_eq,Option.some.injEq] at hl
    by_cases h : a.getLast (by simp [a]) = d
    · have h' : b.getLast (by simp [b]) = !d := by grind
      rw [h] at ha
      rw [h'] at hb
      exact ⟨a.dropLast,b.dropLast,by rw [ha,hb]; exact he⟩
    · have h1 : a.getLast (by simp [a]) = !d := by grind
      have h2 : b.getLast (by simp [b]) = d := by grind
      rw [h1] at ha
      rw [h2] at hb
      exact ⟨b.dropLast,a.dropLast,by rw [hb,ha]; exact he.symm⟩
  obtain ⟨x,y,h⟩ := pair
  exact ⟨l++x,r++y,by simpa only [List.append_assoc,List.cons_append] using
    (show positive ((d::l)++(x++[d])) = positive (((!d)::r)++(y++[!d])) by
      rw [positive_append (d::l),positive_append ((!d)::r),he,h])⟩


theorem free_iff_excursions :
    Function.Injective positive ↔
      ∀ u v, ¬ IdentityCycle (expand (excursion u v)) := by
  classical
  constructor
  · intro hi u v h
    have := hi ((excursion_iff u v).mp h)
    simp at this
  · intro hn
    by_contra hf
    have ex : ∃ n, ∃ a b, a ≠ b ∧ positive a = positive b ∧ a.length+b.length = n := by
      unfold Function.Injective at hf
      push Not at hf
      obtain ⟨a,b,he,hne⟩ := hf
      exact ⟨_,a,b,hne,he,rfl⟩
    obtain ⟨a,b,hne,he,hl⟩ := Nat.find_spec ex
    obtain ⟨d,l,r,rfl,rfl,ht⟩ := trim hne he
      (fun a b ha hb => hl.symm ▸ Nat.find_min' ex ⟨a,b,ha,hb,rfl⟩)
    obtain ⟨x,y,h⟩ := twice he ht
    cases d
    · exact hn x.reverse y ((excursion_iff _ _).mpr (by rw [List.reverse_reverse]; exact h.symm))
    · exact hn y.reverse x ((excursion_iff _ _).mpr (by rw [List.reverse_reverse]; exact h))
end
end Burau4.Compass.Heights
