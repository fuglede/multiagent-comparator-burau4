import Proofs.CompassBeaconSwitch

/-! Track both possible starting poles through a freely reduced word on two squares. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col
noncomputable section

variable {r : Bool → F2} {x y w : F2} {k l : ℤ}

def word (r : Bool → F2) : F2 →* F2 := FreeGroup.lift fun d => square (r d)

def Head (x y : F2) (k : ℤ) (w : F2) :=
  ∃ (v u : Vec), (v=point x ∨ v=point y) ∧ Ready x y u ∧ X w *ᵥ v=act x k u

theorem Head.start (h : X (square x) ≠ X (square y)) (k : ℤ) :
    Head x y k (square x^k) := by
  obtain ⟨_,_,_,e⟩ := edge h
  exact ⟨_,_,.inr rfl,Ready.start e,rfl⟩

theorem Head.more (u : Head x y k w) (l : ℤ) :
    Head x y (l+k) (square x^l*w) := by
  obtain ⟨v,z,a,b,c⟩ := u
  exact ⟨v,z,a,b,by rw [X_mul,← mulVec_mulVec,c,act,act,zpow_add,X_mul,mulVec_mulVec]⟩

theorem Head.turn (u : Head x y k w) (h : X (square x) ≠ X (square y)) (n : k≠0) (l : ℤ) :
    Head y x l (square y^l*w) := by
  obtain ⟨v,z,a,b,c⟩ := u
  exact ⟨v,_,a.symm,(b.move n).switch h,by rw [X_mul,← mulVec_mulVec,c]; rfl⟩

theorem Head.detect (u : Head x y k w) (h : X (square x) ≠ X (square y)) (n : k≠0) :
    X w≠1 := by
  obtain ⟨v,z,a,b,c⟩ := u
  intro t
  rw [t,one_mulVec] at c
  have r := b.move n
  rw [← c] at r
  rcases a with rfl|rfl
  · obtain ⟨_,_,_,p,_⟩ := r
    apply p.ne
    change base*link y x-link y x*link x x=0
    rw [self_link,mul_comm,sub_self]
  obtain ⟨_,_,_,e⟩ := edge h
  exact r.not_ready (Ready.start e)

def sign (s : Bool) : ℤ := if s then 1 else -1

theorem word_cons (r : Bool → F2) (d s : Bool) (w : List (Bool × Bool)) :
    word r (FreeGroup.mk ((d,s)::w)) =
      square (r d) ^ sign s * word r (FreeGroup.mk w) := by
  cases s <;> simp [word,FreeGroup.lift_mk,sign]

def Separated (r : Bool → F2) := ∀ d : Bool, X (square (r d)) ≠ X (square (r (!d)))

theorem Separated.head (u : Separated r) (w : List (Bool × Bool)) (d s : Bool)
    (h : FreeGroup.IsReduced ((d,s)::w)) :
    ∃ k : ℤ, k*sign s > 0 ∧ Head (r d) (r (!d)) k (word r (FreeGroup.mk ((d,s)::w))) := by
  have ss (t : Bool) : sign t*sign t>0 := by cases t <;> decide
  induction w generalizing d s with
  | nil =>
    rw [word_cons,show FreeGroup.mk ([] : List (Bool × Bool)) = 1 from rfl,map_one,mul_one]
    exact ⟨_,ss s,Head.start (u d) _⟩
  | cons p w ih =>
    obtain ⟨e,b⟩ := p
    obtain ⟨t,h'⟩ := FreeGroup.isReduced_cons_cons.mp h
    obtain ⟨k,a,f⟩ := ih e b h'
    rw [word_cons]
    by_cases de : d=e
    · have sb : s=b := t de
      subst e b
      exact ⟨sign s+k,by rw [add_mul]; exact add_pos (ss s) a,f.more (sign s)⟩
    have dn : d = !e := by cases d <;> cases e <;> simp_all
    subst d
    rw [Bool.not_not]
    exact ⟨_,ss s,f.turn (u e) (by intro z; simp [z] at a) (sign s)⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
