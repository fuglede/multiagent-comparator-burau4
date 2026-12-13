import Proofs.CompassRayPrime

/-! A nonempty reduced axis word has no zero entries. -/
namespace Burau4.Compass.Ray
open Polynomial
noncomputable section

def Reduced (l : List Atom) :=
  (∀ x ∈ l, x.n ≠ x.m) ∧ l.IsChain (fun x y => x.a ≠ y.a)
private theorem nonzero {x y : ZMod 3} (h : x ≠ 0) (g : y ≠ 0) : x*y ≠ 0 := by
  revert x y; decide


theorem trimmed_prod (x : Atom) (l : List Atom) (hr : Reduced (x::l)) :
    ∃ (b : Axis) (c : ZMod 3), c ≠ 0 ∧ reduce (prod ((x::l).map trim)) = c • outer x.a b := by
  induction l generalizing x with
  | nil =>
    obtain ⟨c,hc,he⟩ := reduce_trim x (hr.1 _ (by simp))
    exact ⟨_,_,hc,by simpa [prod] using he⟩
  | cons y l ih =>
    obtain ⟨c,hc,he⟩ := reduce_trim x (hr.1 _ (by simp))
    obtain ⟨b,t,ht,hb⟩ := ih y ⟨fun z hz => hr.1 z (List.mem_cons_of_mem _ hz),hr.2.tail⟩
    have hu := dot_ne _ _ (List.isChain_cons_cons.mp hr.2).1
    refine ⟨b,c * (t * (v x.a ⬝ᵥ v y.a)),nonzero hc (nonzero ht hu),?_⟩
    rw [List.map_cons,prod_cons,map_mul,he,hb,smul_mul_assoc,mul_smul_comm,
      outer_mul,← mul_smul,← mul_smul,mul_assoc]

theorem trimmed_full (x : Atom) (l : List Atom) (hr : Reduced (x::l)) :
    Full (prod ((x::l).map trim)) := by
  obtain ⟨b,c,hc,he⟩ := trimmed_prod x l hr
  intro i j hz
  have hh : reduce (prod ((x::l).map trim)) i j = 0 := (congrArg prime hz).trans (map_zero _)
  rw [he,Matrix.smul_apply,smul_eq_mul] at hh
  exact nonzero hc (nonzero (v_ne _ _) (v_ne _ _)) hh

theorem prod_trim (l : List Atom) :
    ∃ r : ℤ[X], r ≠ 0 ∧ prod l = r • prod (l.map trim) := by
  induction l with
  | nil => exact ⟨1,one_ne_zero,(one_smul _ _).symm⟩
  | cons x l ih =>
    obtain ⟨r,hr,he⟩ := ih
    refine ⟨X^min x.n x.m * r,mul_ne_zero (pow_ne_zero _ X_ne_zero) hr,?_⟩
    rw [prod_cons,factor_trim x,he,List.map_cons,prod_cons,smul_mul_assoc,mul_smul_comm,mul_smul]

theorem Reduced.full {l : List Atom} (hr : Reduced l) (hn : l ≠ []) : Full (prod l) := by
  obtain ⟨r,hr',he⟩ := prod_trim l
  obtain _|⟨x,l⟩ := l
  · contradiction
  intro i j
  rw [he,Matrix.smul_apply,smul_eq_mul]
  exact mul_ne_zero hr' (trimmed_full _ _ hr i j)

end
end Burau4.Compass.Ray
