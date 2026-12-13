import Proofs.ReflectionNormalForm
import Proofs.TurnDegrees

/-! Record the direction of each step through the three reflection
colors. In moving bases the two step matrices are linear polynomials. -/
namespace Burau4.Compass
open ReflectionWords NormalizedReflectionFrame LaurentPolynomial Polynomial
noncomputable section

abbrev PM := Matrix (Fin 3) (Fin 3) ℤ[X]
abbrev ZM := Matrix (Fin 3) (Fin 3) ℤ

/-- Positive direction is S → T → U → S. -/
def next : Color → Bool → Color
  | none, true => some true
  | none, false => some false
  | some true, true => some false
  | some true, false => none
  | some false, true => none
  | some false, false => some true

def up : Color → Bool → ℕ
  | none, _ => 1
  | some true, true => 1
  | _, _ => 0

def step {K : Type*} [CommRing K] (x : K) : Bool → Matrix (Fin 3) (Fin 3) K
  | true => !![-1-x,-1-x,-x; x,0,0; 0,1,0]
  | false => !![-1-x,-1,-1-x; 0,0,x; 1,0,0]

def pencil (l : List Bool) : PM := (l.map (step X)).prod

theorem pencil_cons (d : Bool) (l : List Bool) :
    pencil (d::l) = step X d * pencil l := rfl

theorem pencil_append (l r : List Bool) :
    pencil (l++r) = pencil l * pencil r := by simp [pencil]

def u : R := -T (-1)
def z : R := -t

theorem uz : u*z = 1 := by rw [u,z,t,neg_mul_neg,← T_add]; exact T_zero
theorem zu : z*u = 1 := (mul_comm _ _).trans uz

def incl : ℤ[X] →+* R :=
  invert.toRingHom.comp (toLaurent.comp (compRingHom (-X)))

theorem incl_X : incl X = u := by simp [incl,u]

theorem incl_injective : Function.Injective incl := by
  apply invert.injective.comp
  apply toLaurent_injective.comp
  intro f g h
  change f.comp (-X) = g.comp (-X) at h
  have he := congrArg (fun p : ℤ[X] => p.comp (-X)) h
  simpa [comp_assoc] using he

def liftP : PM →+* M := incl.mapMatrix

theorem lift_injective : Function.Injective liftP := Matrix.map_injective incl_injective

theorem lift_step (d : Bool) : liftP (step X d) = step u d := by
  change (step X d).map incl = _
  apply Matrix.ext
  intro i j
  cases d <;> fin_cases i <;> fin_cases j <;> simp [step,incl_X]

def frame : Color → M
  | none => !![1,0,u; -1,-1-z,-1; 0,z,0]
  | some true => !![0,1,1; -1-z,-z,-1; z,0,0]
  | some false => !![1,z,0; -z,-z,-1-z; 0,0,z]

theorem frame_det (i : Color) : (frame i).det ≠ 0 := by
  have hn : z-1 ≠ 0 := by
    intro he
    have hh := congrArg LaurentPolynomial.degree (sub_eq_zero.mp he)
    rw [z,t,(TurnDegrees.ends_T 1).neg.hi,TurnDegrees.ends_one.hi] at hh
    exact (by decide : (1 : ℤ) ≠ 0) (WithBot.coe_injective hh)
  have hz : z ≠ 0 := left_ne_zero_of_mul_eq_one zu
  rcases i with _|(_|_)
  · convert hn using 2; simp [frame,Matrix.det_fin_three,uz]; ring
  · convert mul_ne_zero hz (mul_ne_zero hz hn) using 2; simp [frame,Matrix.det_fin_three]; ring
  · convert mul_ne_zero hz hn using 2; simp [frame,Matrix.det_fin_three]; ring


theorem reflection_T :
    (reflection (some true)).val =
      !![1,0,0; 0,-z-u-1,(-z-u)*(1+u); 0,1+z,-(-z-u-1)] := by
  rw [reflection_b]
  have hs : LaurentNorm.s = -z-u := by simp [z,u,LaurentNorm.s,t,sub_eq_add_neg]
  change TurnDegrees.E.val = _
  rw [TurnDegrees.E_val,hs]
  simp [u,z,sub_eq_add_neg]

theorem reflection_U : (reflection (some false)).val =
    !![0,u,0; z,0,0; 0,0,1] := by
  rw [reflection_a,Units.val_mul,folded,FreeGroup.lift_apply_of]
  change Matrix.diagonal ![u,z,1] * !![0,1,0;1,0,0;0,0,1] = _
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp

end
end Burau4.Compass
