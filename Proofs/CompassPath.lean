import Proofs.CompassMove

/-! Clockwise and counterclockwise steps encode all cyclically
reduced reflection words of length greater than one. -/
namespace Burau4.Compass
open ReflectionWords NormalizedReflectionFrame Polynomial
noncomputable section

def finish : Color → List Bool → Color
  | i,[] => i
  | i,d::l => finish (next i d) l

def route : Color → List Bool → List Color
  | _,[] => []
  | i,d::l => i :: route (next i d) l

def asc : Color → List Bool → ℕ
  | _,[] => 0
  | i,d::l => up i d + asc (next i d) l

def index : Color → ℕ
  | none => 0
  | some true => 1
  | some false => 2

theorem finish_append (i : Color) (l r : List Bool) :
    finish i (l++r) = finish (finish i l) r := by
  induction l generalizing i <;> simp [finish, *]

theorem route_length (i : Color) (l : List Bool) : (route i l).length = l.length := by
  induction l generalizing i <;> simp [route, *]

theorem weight (i : Color) (l : List Bool) :
    3 * asc i l + index i = l.length + l.count true + index (finish i l) := by
  induction l generalizing i with
  | nil => simp [asc,finish]
  | cons d l ih =>
    have hh := ih (next i d)
    rcases i with _|(_|_) <;> cases d <;>
      simp [asc,finish,up,index,next] at hh ⊢ <;> omega

theorem route_chain (i : Color) (l : List Bool) :
    (route i l ++ [finish i l]).IsChain (· ≠ ·) := by
  induction l generalizing i with
  | nil => simp [route]
  | cons d l ih =>
    rw [route,finish,List.cons_append,List.isChain_cons]
    refine ⟨?_,ih _⟩
    have hh : (route (next i d) l ++ [finish (next i d) l]).head? = some (next i d) := by
      cases l <;> rfl
    rw [hh]
    intro a ha
    have he : next i d = a := by simpa using ha
    subst a
    rcases i with _|(_|_) <;> cases d <;> decide

theorem encode (i : Color) (l : List Color) (h : (i::l).IsChain (· ≠ ·)) :
    ∃ b, route i b ++ [finish i b] = i::l := by
  induction l generalizing i with
  | nil => exact ⟨[],rfl⟩
  | cons j l ih =>
    obtain ⟨hne,h⟩ := List.isChain_cons_cons.mp h
    obtain ⟨b,hb⟩ := ih j h
    have hh : ∃ d, next i d = j := by
      rcases i with _|(_|_) <;> rcases j with _|(_|_) <;> first | contradiction | decide
    obtain ⟨d,rfl⟩ := hh
    exact ⟨d::b,congrArg (i :: ·) hb⟩


theorem encode_cycle {l : List Color} (h : l.IsChain (· ≠ ·))
    (hc : ∀ a ∈ l.getLast?, ∀ b ∈ l.head?, a ≠ b) (hn : l ≠ []) :
    ∃ i b, finish i b = i ∧ route i b = l := by
  cases l with
  | nil => contradiction
  | cons i l =>
    have hh : ((i::l) ++ [i]).IsChain (· ≠ ·) :=
      List.isChain_append.mpr ⟨h,by simp,hc⟩
    obtain ⟨b,hb⟩ := encode i (l ++ [i]) hh
    change route i b ++ [finish i b] = (i::l) ++ [i] at hb
    have hr := List.append_inj_left' hb rfl
    rw [hr,List.append_cancel_left_eq] at hb
    exact ⟨i,b,by simpa using hb,hr⟩

theorem transfer (i : Color) (l : List Bool) :
    u^(asc i l) • ((eval (route i l)).val * frame (finish i l)) =
      frame i * liftP (pencil l) := by
  induction l generalizing i with
  | nil => simp [route,asc,finish,ReflectionWords.eval,pencil]
  | cons d l ih =>
    rw [route,finish,asc,pencil_cons,map_mul,lift_step,pow_add,mul_smul]
    have he (r : List Color) : eval (i::r) = reflection i * eval r := rfl
    rw [he,Units.val_mul,mul_assoc,← mul_smul_comm,ih,← mul_assoc,← smul_mul_assoc,move,mul_assoc]


def high (l : List Bool) := (l.length + l.count true) / 3

def Closed (l : List Bool) := (l.length + l.count true) % 3 = 0

theorem closed_iff (i : Color) (l : List Bool) :
    Closed l ↔ finish i l = i := by
  have he := weight i l
  unfold Closed
  constructor
  · intro hm
    revert he
    generalize finish i l = j
    intro he
    rcases i with _|(_|_) <;> rcases j with _|(_|_) <;> simp [index] at * <;> omega
  · intro hf
    rw [hf] at he
    omega

theorem high_eq (i : Color) {l : List Bool} (h : Closed l) : high l = asc i l := by
  have he := weight i l
  rw [(closed_iff _ _).mp h] at he
  unfold high
  omega

theorem transfer_pow (i : Color) {l : List Bool} (h : Closed l) (k : ℕ) :
    u^(high l * k) • ((eval (route i l)^k).val * frame i) =
      frame i * liftP (pencil l ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he := transfer i l
    rw [(closed_iff _ _).mp h,← high_eq i h] at he
    rw [Nat.mul_succ,add_comm,pow_add,mul_smul,pow_succ',pow_succ' (pencil l),
      Units.val_mul,mul_assoc,← mul_smul_comm,ih,← mul_assoc,← smul_mul_assoc,he,mul_assoc,map_mul]

end
end Burau4.Compass
