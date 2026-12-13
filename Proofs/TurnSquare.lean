import Proofs.TurnOccurrences
import Proofs.TurnFiveSide

/-! For a square relation with seven edge reflections per half, the
number of swaps in the half is even. This kills the residual power
of the axis, so both halves normalize in exactly the same way. -/
namespace Burau4.TurnCollection
open TurnDegrees ReflectionWords
noncomputable section

private theorem pass_segment (m : ℤ) (w : List ℤ) :
    a^m * segment w = segment (w.map (m+·)) * a^m := by
  induction w with
  | nil => simp
  | cons i l ih =>
    have hh : a^m * letter i = letter (m+i) * a^m := by
      rw [letter,letter,← mul_assoc,← mul_assoc,← zpow_add,mul_assoc _ (a^(-(m+i))) _,
        ← zpow_add,show -(m+i)+m = -i by omega]
    simp only [seg_cons,List.map_cons,← mul_assoc,hh]
    rw [mul_assoc,ih,mul_assoc]

private theorem pass_path (l : List (List ℤ)) (m : ℤ) :
    ∃ r, a^m * path l = path r * a^(if l.length % 2 = 0 then m else -m) := by
  induction l generalizing m with
  | nil => exact ⟨[],by simp⟩
  | cons w l ih =>
    obtain ⟨r,hr⟩ := ih (-m)
    refine ⟨(w.map (m+·))::r,?_⟩
    rw [path_cons,path_cons,← mul_assoc,← mul_assoc,pass_segment,mul_assoc _ (a^m) S,pass,
      ← mul_assoc, mul_assoc _ (a^(-m)) _,hr,← mul_assoc,List.length_cons]
    split_ifs <;> first | rfl | omega | simp

private theorem zero_axis (l : List (List ℤ)) (w : List ℤ) (m : ℤ)
    (hp : l.length % 2 = 0) (he : rep ((path l * segment w * a^m)^2) = 1) : m = 0 := by
  obtain ⟨r,hr⟩ := pass_path l m
  rw [ite_eq_left hp] at hr
  have hh : (path l * segment w * a^m)^2 =
      (path l * segment w) * (path r * segment (w.map (m+·))) * a^(m+m) := by
    rw [pow_two,mul_assoc,← mul_assoc (a^m),← mul_assoc (a^m),hr,
      mul_assoc (path r) (a^m),pass_segment,zpow_add]
    simp only [mul_assoc]
  rw [hh,map_mul,map_zpow,rep_a,mul_eq_one_iff_eq_inv,← zpow_neg] at he
  have hf := ((fixed_path l).mul (fixed_segment w)).mul
    ((fixed_path r).mul (fixed_segment (w.map (m+·))))
  rw [← map_mul,← map_mul,← map_mul,he] at hf
  have := drift_zero hf
  omega

private def BadSquare (x : G) : Prop := rep (x^2) = 1 ∧ x^2 ≠ 1

private theorem turn_square {x y : G} (h : BadSquare (x*y)) : BadSquare (y*x) := by
  simp only [BadSquare,pow_two,← mul_assoc] at h ⊢
  have e : y*x*y*x = y*(x*y*x) := by simp [mul_assoc]
  rw [e,map_mul]
  rw [map_mul] at h
  exact ⟨mul_eq_one_comm.mp h.1,fun t => h.2 (mul_eq_one_comm.mp t)⟩

private def Short (n : ℕ) :=
  ∃ (l : List (List ℤ)) (w : List ℤ), l.length = n ∧ n % 2 = 0 ∧
    mass l + w.length ≤ 7 ∧ BadSquare (path l * segment w)


private theorem least_short {n : ℕ} (h : Short n) (hm : ∀ k < n, ¬Short k) :
    ∃ l, l.length = 6 ∧ mass l = 7 ∧ BadSquare (path l) ∧ (∀ v ∈ l, segment v ≠ 1) := by
  obtain ⟨l,w,rfl,hp,hk,he⟩ := h
  have ex : ∃ v, List.length v = l.length ∧ mass v ≤ 7 ∧ BadSquare (path v) := by
    cases l with
    | nil =>
      unfold BadSquare at he
      simp only [path_nil,one_mul,pow_two,← seg_append] at he
      exact (he.2 (segment_inj _ he.1)).elim
    | cons x l =>
      refine ⟨(w++x)::l,rfl,?_,?_⟩
      · simp [mass] at hk ⊢
        omega
      simpa only [path_cons,seg_append,mul_assoc] using turn_square he
  obtain ⟨r,hr,hk',hb⟩ := ex
  have heq : path (r++r) * segment [] * a^(0 : ℤ) = path r ^ 2 := by simp [pow_two]
  obtain ⟨s,hs,hl,hu,hev,hmass,he'⟩ := bounded_path (r++r) [] 0
    (by rw [heq]; exact hb.1) (by rw [heq]; exact hb.2)
  have := mass_ge_fourteen hs hl hev he'
  simp only [mass,List.length_nil,List.flatten_append,List.length_append] at hmass
  simp only [List.length_append] at hu
  change 14 ≤ s.flatten.length at this
  have ht' : mass r = 7 := by unfold mass at *; omega
  have hn : ∀ v ∈ r, segment v ≠ 1 := by
    intro v hv hz
    obtain ⟨p,q,rfl⟩ := List.append_of_mem hv
    rw [path_append,path_cons,hz,one_mul,← mul_assoc] at hb
    have hh := turn_square hb
    rw [← mul_assoc,← path_append] at hh
    generalize hg : q++p = s at hh
    have hs : s.length + 1 = l.length := by
      simp only [← hg,List.length_append,List.length_cons] at hr ⊢
      omega
    cases s using List.reverseRecOn with
    | nil => simp at hs; omega
    | append_singleton t x =>
      simp only [List.length_append,List.length_cons,List.length_nil] at hs
      apply hm t.length (by omega)
      refine ⟨t,x,rfl,by omega,?_,?_⟩
      · have ht := congrArg mass hg
        simp [mass] at ht hk' ⊢
        omega
      simpa only [path_append,path_cons,path_nil,mul_one,mul_assoc,SS] using hh
  have ht : r.length ≤ mass r := by
    clear * - hn
    induction r with
    | nil => exact le_rfl
    | cons x r ih =>
      have := ih (fun y hy => hn y (by simp [hy]))
      have hx := List.length_pos_iff.mpr (show x ≠ [] from
        fun e => hn x (by simp) (by rw [e,seg_nil]))
      simp [mass] at this ⊢
      omega
  exact ⟨r,by omega,by omega,hb,hn⟩


private theorem no_short (ex : ∃ n, Short n) : False := by
  classical
  obtain ⟨r,hr,hk,hb,hn⟩ := least_short (Nat.find_spec ex) (fun _ => Nat.find_min ex)
  have he : ∃ v ∈ r, 2 ≤ v.length := by
    by_contra! h
    suffices mass r ≤ r.length by omega
    clear * - h
    induction r with
    | nil => exact le_rfl
    | cons x r ih =>
      have := ih (fun y hy => h y (by simp [hy]))
      have hx := h x (by simp)
      simp [mass] at this ⊢
      omega
  obtain ⟨v,hv,hl⟩ := he
  have hv' := hn v hv
  obtain ⟨p,q,rfl⟩ := List.append_of_mem hv
  rw [path_append] at hb
  have e := turn_square hb
  rw [← path_append,List.cons_append] at e
  have ha : ∀ x ∈ q++p, 1 ≤ x.length := by
    intro x hx
    apply List.length_pos_iff.mpr
    intro h
    exact hn x (by simp at hx; simp; tauto) (by rw [h,seg_nil])
  have hs : (q++p).length = 5 := by simp at hr ⊢; omega
  have hm : v.length + mass (q++p) = 7 := by simp [mass] at hk ⊢; omega
  generalize q++p = s at e ha hs hm
  obtain ⟨a,t,rfl⟩ := List.exists_cons_of_ne_nil (show s ≠ [] from by
    intro h; simp [h] at hs)
  obtain ⟨b,c,d,f,rfl⟩ := List.length_eq_four.mp (show t.length = 4 from by simpa using hs)
  simp [mass] at hm
  simp at ha
  obtain ⟨i,j,rfl⟩ := List.length_eq_two.mp (show v.length = 2 by omega)
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (show a.length = 1 by omega)
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (show b.length = 1 by omega)
  obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp (show c.length = 1 by omega)
  obtain ⟨d,rfl⟩ := List.length_eq_one_iff.mp (show d.length = 1 by omega)
  obtain ⟨f,rfl⟩ := List.length_eq_one_iff.mp (show f.length = 1 by omega)
  have hne : i ≠ j := by
    rintro rfl
    apply hv'
    simp [letter,mul_assoc,← mul_assoc edge edge,EE]
  have hid := e.1
  rw [map_pow,rep_path] at hid
  exact Sides.no_seven (a := a) (b := b) (c := c) (d := d) (e := f) hne hid

/-- A nontrivial square in the kernel with odd-length root
requires at least eight of each color in that root. -/
theorem square_spelling_counts (L : List Color) (hp : L.length % 2 = 1)
    (hn : spelling L ^ 2 ≠ 1) (he : rep (spelling L ^ 2) = 1) (c : Color) :
    8 ≤ L.count c := by
  apply all_counts hn he _ c
  intro M hm h e
  have hb : 14 ≤ (M++M).count (some true) := by
    have hs : spelling (M++M) = spelling M ^ 2 := by simp [spelling,pow_two]
    exact spelling_counts _ (by rwa [hs]) (by rwa [hs]) _
  rw [List.count_append] at hb
  by_contra! ht
  obtain ⟨l,w,m,hk,hl,hg⟩ := price M
  have hp' : l.length % 2 = 0 := by omega
  rw [hg] at h e
  obtain rfl := zero_axis l w m hp' e
  rw [zpow_zero,mul_one] at h e
  exact no_short ⟨l.length,l,w,rfl,hp',by omega,⟨e,h⟩⟩

end
end Burau4.TurnCollection
