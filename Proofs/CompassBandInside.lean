import Proofs.CompassBandTrivial

/-! The subgroup on the two central labels is faithful and has the vertex form. -/
namespace Burau4.Compass.Signal.Band
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open NormalizedReflectionFrame

def sign (d : Bool) : ℤ := if d then -1 else 1

def Y (v : Walk) := exchange (plain v)

theorem Y_cons (i : ℤ) (d : Bool) (v : Walk) :
    Y ((i,d)::v) = generator i (sign d) * Y v := by
  cases d <;> simp [Y,plain,sign,generator,exchange_a,exchange_b]

theorem Y_append (u v : Walk) : Y (u++v) = Y u * Y v := by
  induction u with
  | nil => simp [Y,plain]
  | cons p u ih =>
    obtain ⟨i,d⟩ := p
    rw [List.cons_append,Y_cons,Y_cons,ih,mul_assoc]

theorem gen_inv (i k : ℤ) : (generator i k)⁻¹ = generator i (-k) := by
  simp [generator,mul_inv_rev,mul_assoc]

theorem gen_vertex {i : ℤ} (h : i = 0 ∨ i = 1) (k : ℤ) : Vertex (generator i k) := by
  rcases h with rfl|rfl
  · exact vertex_zero _
  · exact vertex_one_gen _

def out : Walk → Walk
  | [] => []
  | (i,d)::l => if i = 0 ∨ i = 1 then out l else (i,d)::out l

theorem inside {v : Walk} (h : out v = []) :
    Vertex (Y v) ∧ Vertex (Y v)⁻¹ ∧ radius v = 0 := by
  induction v with
  | nil =>
    have he : Y [] = 1 := map_one exchange
    rw [he,inv_one]
    exact ⟨vertex_one,vertex_one,rfl⟩
  | cons p v ih =>
    obtain ⟨i,d⟩ := p
    rw [out] at h
    split at h
    next hi =>
      obtain ⟨a,b,c⟩ := ih h
      rw [Y_cons,mul_inv_rev,gen_inv,radius,c,add_zero]
      exact ⟨(gen_vertex hi _).mul a,b.mul (gen_vertex hi _),by rcases hi with rfl|rfl <;> decide⟩
    next => contradiction

theorem inside_free {v : Walk} (h : out v = []) (hk : folded (Y v) = 1) : Y v = 1 := by
  by_contra hn
  have hc : Collected (TurnCollection.embed (Y v)) 0 := by
    simpa [Y,(inside h).2.2] using collect_plain v TurnCollection.start
  have hh : rep (TurnCollection.embed (Y v)) = 1 := by
    rw [ReflectionWords.extendedFolded_inl]; exact hk
  have he := collected_bound hc hh
    (fun e => hn (SemidirectProduct.inl_injective (e.trans (map_one _).symm)))
  omega

theorem out_append (u v : Walk) : out (u++v) = out u ++ out v := by
  induction u with
  | nil => rfl
  | cons p u ih =>
    obtain ⟨i,d⟩ := p
    rw [List.cons_append,out,out,ih]
    split <;> rfl

theorem first_out {v l : Walk} {i : ℤ} {d : Bool} (h : out v = (i,d)::l) :
    i ≠ 0 ∧ i ≠ 1 ∧ ∃ x y, v = x ++ (i,d)::y ∧ out x = [] ∧ out y = l := by
  induction v with
  | nil => contradiction
  | cons p v ih =>
    obtain ⟨j,b⟩ := p
    rw [out] at h
    split at h
    next hj =>
      obtain ⟨a,c,x,y,rfl,e,f⟩ := ih h
      exact ⟨a,c,(j,b)::x,y,rfl,by rw [out,ite_eq_left hj,e],f⟩
    next hj =>
      obtain ⟨⟨rfl,rfl⟩,he⟩ := by simpa using h
      exact ⟨by omega,by omega,[],v,rfl,rfl,he⟩


theorem two_free {v : Walk} {i : ℤ} {d : Bool}
    (ho : out v = [(i,d),(i,!d)]) (hk : folded (Y v) = 1) : Y v = 1 := by
  obtain ⟨hi,hj,a,l,rfl,ha,hl⟩ := first_out ho
  obtain ⟨_,_,b,c,rfl,hb,hc⟩ := first_out hl
  have hn : sign (!d) = -sign d := by cases d <;> decide
  have hg : generator i (sign (!d)) = (generator i (sign d))⁻¹ := by rw [hn,gen_inv]
  rw [Y_append,Y_cons,Y_append,Y_cons,hg] at hk ⊢
  let z := generator i (sign d)
  have he : folded (Y b) * folded z⁻¹ = folded z⁻¹ * folded ((Y a)⁻¹ * (Y c)⁻¹) := by
    change folded (Y a * (z * (Y b * (z⁻¹ * Y c)))) = 1 at hk
    simp only [map_mul,map_inv] at hk ⊢
    rw [mul_eq_one_iff_eq_inv,eq_comm] at hk
    rw [← mul_assoc (folded (Y b)),← mul_assoc (folded z)] at hk
    rw [← mul_assoc,← hk]
    group
  have hx : X (Y b) * X z⁻¹ = X z⁻¹ * X ((Y a)⁻¹ * (Y c)⁻¹) := by
    rw [← X_mul,← X_mul,X,X,map_mul,map_mul,he]
  have hv : V z⁻¹ = 1 := by rw [show z = _ from rfl,gen_inv,gen_value]
  have ht : D z⁻¹ 1 0 + D z⁻¹ 2 0 ≠ 0 := by
    unfold z
    rw [gen_inv]
    exact transverse hi hj (by cases d <;> decide)
  have h1 := trivial (inside hb).1 ((inside ha).2.1.mul (inside hc).2.1) hv ht hx
  have h2 := inside_free hb h1
  rw [h2,one_mul,mul_inv_cancel_left] at hk ⊢
  rw [← Y_append] at hk ⊢
  exact inside_free (by rw [out_append,ha,hc]; rfl) hk
end
end Burau4.Compass.Signal.Band
