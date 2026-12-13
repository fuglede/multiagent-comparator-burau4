import Proofs.CompassMatchActive

/-! Three arbitrary disjoint blocks. The previous alternation theorem handles every pattern outside the two alternating cases. -/
namespace Burau4.Compass.Match
open Polynomial Matrix
noncomputable section

open Ray (Cmd width slots frameWord)
open Cusp (pq directions dirs_append dirs_length)
open OpenSlot (MinimalLine)

theorem pq_sublist {l : List Cmd} (h : pq l) : [true,false].Sublist (directions l) := by
  obtain ⟨u,a,v,b,t,rfl⟩ := h
  rw [dirs_append,directions,dirs_append,directions]
  exact ((List.Sublist.cons_cons false (List.nil_sublist _)).trans
    (List.sublist_append_right _ _)).cons_cons true |>.trans (List.sublist_append_right _ _)

theorem alternate (d e f : Bool) (h : [true,false].Sublist [d,e,f])
    (k : [true,false].Sublist [f,e,d]) : d = !e ∧ f = !e := by
  revert h k
  cases d <;> cases e <;> cases f <;> decide

def triple (u v w z : List Bool) (d e f : Bool) (a b c : ℕ) :=
  u ++ (List.replicate a d ++ (v ++ (List.replicate b e ++
    (w ++ (List.replicate c f ++ z)))))

theorem dirs_frame (u : List Bool) : directions (frameWord u) = [] :=
  List.length_eq_zero_iff.mp ((dirs_length _).trans (Cusp.frame_slots u))

theorem width_frame (u : List Bool) : width (frameWord u) = u.length := by
  simpa [frameWord,width,Ray.word,slots] using Ray.framed_width [] u []

variable {u v w z : List Bool} {d e f : Bool} {a b c : ℕ}

theorem triple_six (h : MinimalLine (triple u v w z d e f (6*a) (6*b) (6*c))) :
    min (6*a) (min (6*b) (6*c)) ≤ u.length + v.length + w.length + z.length + 14 := by
  by_contra! hh
  let l := frameWord u ++ (.grow d (2*a) :: (frameWord v ++ (.grow e (2*b) ::
    (frameWord w ++ (.grow f (2*c) :: frameWord z)))))
  have he : Cusp.expand l = triple u v w z d e f (6*a) (6*b) (6*c) := by
    have hu (x : Bool) (m : ℕ) (t : List Cmd) :
        Cusp.expand (.grow x (2*m) :: t) = List.replicate (6*m) x ++ Cusp.expand t := by
      simp [Cusp.expand,Ray.shortWord,← Nat.mul_assoc]
    simp only [l,Cusp.expand_append,Cusp.fixed_frame,hu,triple]
  have hd : directions l = [d,e,f] := by simp [l,dirs_append,dirs_frame,directions]
  have hn : slots l = 3 := by rw [← dirs_length,hd]; rfl
  have hw : width l = u.length + v.length + w.length + z.length + 6 := by
    have hu (x : Bool) (m : ℕ) (t : List Cmd) :
        width (.grow x m :: t) = width t + 2 := by simp [width,slots,Ray.word]; omega
    simp only [l,Ray.width_append,width_frame,hu]
    omega
  have hl : Cusp.large (width l + 3) l := by
    intro x m hm
    simp [l,frameWord] at hm
    omega
  rw [← he] at h
  obtain ⟨hp,hq⟩ := Cusp.turns h (by omega) hl
  have hi := pq_sublist hp
  have hj := pq_sublist hq
  rw [Cusp.dirs_rev,hd] at hj
  rw [hd] at hi
  obtain ⟨rfl,rfl⟩ := alternate d e f hi hj
  rw [he] at h
  exact hh.not_ge (Frame.limit (f := ⟨u,v,w,z,e⟩) (a := a) (b := b) (c := c)
    (by simpa [Frame.word,Frame.front,Frame.rear,run,triple] using h))


theorem triple_min (h : MinimalLine (triple u v w z d e f a b c)) :
    min a (min b c) ≤ u.length + v.length + w.length + z.length + 34 := by
  have he (m : ℕ) (g : Bool) : List.replicate m g =
      List.replicate (6*(m/6)) g ++ List.replicate (m%6) g := by
    rw [List.replicate_append_replicate,Nat.div_add_mod]
  have ht := triple_six (a := a/6) (b := b/6) (c := c/6) (d := d) (e := e) (f := f)
    (u := u) (v := List.replicate (a%6) d ++ v) (w := List.replicate (b%6) e ++ w)
    (z := List.replicate (c%6) f ++ z) (by
      unfold triple at h ⊢
      rw [he a,he b,he c] at h
      simpa only [List.append_assoc] using h)
  simp only [List.length_append,List.length_replicate] at ht
  omega

theorem triple_sum (h : MinimalLine (triple u v w z d e f a b c)) :
    a + b + c ≤ 7 * (u.length + v.length + w.length + z.length) + 168 := by
  have ha := (Cusp.pair_limit (u := u ++ List.replicate a d ++ v) (v := w) (t := z)
    (a := b) (b := c) (d := e) (e := f) h (by simp [triple])).2
  have hb := (Cusp.pair_limit (u := u) (v := v ++ List.replicate b e ++ w) (t := z)
    (a := a) (b := c) (d := d) (e := f) h (by simp [triple])).2
  have hc := (Cusp.pair_limit (u := u) (v := v) (t := w ++ List.replicate c f ++ z)
    (a := a) (b := b) (d := d) (e := e) h (by simp [triple])).2
  simp only [List.length_append,List.length_replicate] at ha hb hc
  have := triple_min h
  omega
end
end Burau4.Compass.Match
