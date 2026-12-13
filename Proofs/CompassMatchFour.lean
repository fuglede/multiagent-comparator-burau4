import Proofs.CompassMatchTwo

/-! A sufficiently long selection in a minimal return must now have at least four slots. -/
namespace Burau4.Compass.Match
open Polynomial Matrix
noncomputable section


open Ray (Cmd width slots frameWord)
open Cusp (large)
open OpenSlot (MinimalLine)

theorem triple_three {u v w z : List Bool} {d e f : Bool} {a b c : ℕ}
    (h : MinimalLine (triple u v w z d e f (3*a) (3*b) (3*c))) :
    min (3*a) (min (3*b) (3*c)) ≤ u.length + v.length + w.length + z.length + 26 := by
  have he (m : ℕ) (g : Bool) : List.replicate (3*m) g =
      List.replicate (6*(m/2)) g ++ List.replicate (3*(m%2)) g := by
    rw [List.replicate_append_replicate]; congr 1; omega
  have ht := triple_six (a := a/2) (b := b/2) (c := c/2) (d := d) (e := e) (f := f)
    (u := u) (v := List.replicate (3*(a%2)) d ++ v) (w := List.replicate (3*(b%2)) e ++ w)
    (z := List.replicate (3*(c%2)) f ++ z) (by
      unfold triple at h ⊢
      rw [he a,he b,he c] at h
      simpa only [List.append_assoc] using h)
  simp only [List.length_append,List.length_replicate] at ht
  omega

theorem fixed_width {l : List Cmd} (h : slots l = 0) : width l = (Cusp.expand l).length := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    cases c with
    | grow d k => simp [slots] at h
    | fixed d =>
      have he : width (.fixed d :: l) = width l + 1 := by simp [width,slots,Ray.word]; omega
      rw [he,ih h]
      rfl

theorem cut {l : List Cmd} {k n : ℕ} (h : slots l = k+1) (hl : large n l) :
    ∃ (u : List Bool) (d : Bool) (a : ℕ) (t : List Cmd),
      Cusp.expand l = OpenSlot.run u d (3*a) (Cusp.expand t) ∧ width l = u.length + width t + 2 ∧
      slots t = k ∧ large n t ∧ n ≤ 3*a := by
  obtain ⟨u,d,a,t,rfl⟩ := Cusp.split_first (show 0 < slots l by omega)
  simp [Ray.slots_append,Cusp.frame_slots,slots] at h
  refine ⟨u,d,a,t,Cusp.expand_first _ _ _ _,?_,h,?_,hl d a (by simp)⟩
  · rw [Ray.width_append,width_frame]
    simp [width,slots,Ray.word]
    omega
  · exact fun g m hm => hl g m (by simp [hm])

theorem four {l : List Cmd} (h : MinimalLine (Cusp.expand l)) (hn : 0 < slots l)
    (hl : large (width l + 21) l) : 4 ≤ slots l := by
  have ht := Cusp.three h hn (fun d m hm => (by omega : width l + 3 ≤ width l + 21).trans
    (hl d m hm))
  by_contra! hh
  obtain ⟨u,d,a,r,he,hu,hr,h₁,ha⟩ := cut (k := 2) (by omega : slots l = 2+1) hl
  obtain ⟨v,e,b,s,hf,hv,hs,h₂,hb⟩ := cut (k := 1) hr h₁
  obtain ⟨w,f,c,t,hg,hw,ht',_,hc⟩ := cut (k := 0) hs h₂
  rw [he,hf,hg] at h
  have := fixed_width ht'
  have := triple_three (u := u) (v := v) (w := w) (z := Cusp.expand t)
    (d := d) (e := e) (f := f) (a := a) (b := b) (c := c) h
  omega

end
end Burau4.Compass.Match
