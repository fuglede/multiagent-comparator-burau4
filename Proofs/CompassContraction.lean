import Proofs.CompassBuckets

/-! Shorten each run by a multiple of six. This preserves closure
and parity. Any run of at least 6N letters strictly shortens. -/
namespace Burau4.Compass
noncomputable section

abbrev Runs := List (Bool × ℕ)

def writeRuns (l : Runs) := l.flatMap (fun p => List.replicate p.2 p.1)

def shrink (N i j n : ℕ) := 6*contract N i j (n/6) + n%6

def shorter (N i j : ℕ) (l : Runs) :=
  writeRuns (l.map fun p => (p.1,shrink N i j p.2))

theorem write_cons (p : Bool × ℕ) (l : Runs) :
    writeRuns (p::l) = List.replicate p.2 p.1 ++ writeRuns l := rfl

theorem shorter_cons (N i j : ℕ) (p : Bool × ℕ) (l : Runs) :
    shorter N i j (p::l) = List.replicate (shrink N i j p.2) p.1 ++ shorter N i j l := rfl

variable {N B i j : ℕ}

theorem Shift.length (h : Shift N B i j) (l : Runs) :
    (shorter N i j l).length ≤ (writeRuns l).length ∧
    ((shorter N i j l).length = (writeRuns l).length → ∀ p ∈ l, p.2 < 6*N) := by
  induction l with
  | nil => simp [shorter,writeRuns]
  | cons p l ih =>
    rw [shorter_cons,write_cons,List.length_append,List.length_append,
      List.length_replicate,List.length_replicate,shrink]
    have := h.contract_le (p.2/6)
    refine ⟨by omega,fun he q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl|hq
    · by_contra! hge
      have := h.contract_lt (show N ≤ q.2/6 by omega)
      omega
    · exact ih.2 (by omega) _ hq

/-- Keep each direction and residue while changing the quotients. -/
def Track (A N B : ℕ) (l r : Runs) :=
  List.Forall₂ (fun p q => p.1 = q.1 ∧ p.2%6 = q.2%6 ∧ Band A N B (p.2/6) (q.2/6)) l r

def down (N i j : ℕ) (l : Runs) := l.map fun p => (p.1,shrink N i j p.2)

theorem Shift.track (h : Shift N B i j) {l : Runs} (hb : SameBox N B i j l) :
    Track (N-(j-i)) N B l (down N i j l) := by
  refine List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr ?_)
  intro p hp
  dsimp only [shrink]
  rw [show (6*contract N i j (p.2/6)+p.2%6)/6 = contract N i j (p.2/6) by omega]
  exact ⟨rfl,by omega,h.close (hb p hp)⟩

variable {A n m : ℕ} {l r : Runs}

theorem Track.data (hb : Track A N B l r) :
    (Closed (writeRuns r) ↔ Closed (writeRuns l)) ∧
    (writeRuns r).length % 2 = (writeRuns l).length % 2 := by
  suffices hh : (writeRuns r).length % 6 = (writeRuns l).length % 6 ∧
      (writeRuns r).count true % 6 = (writeRuns l).count true % 6 by
    unfold Closed
    omega
  induction hb with
  | nil => exact ⟨rfl,rfl⟩
  | @cons p q l r hp _ ih =>
    obtain ⟨d,n⟩ := p
    obtain ⟨e,m⟩ := q
    obtain ⟨rfl,he,_⟩ := hp
    rw [write_cons,write_cons]
    cases d <;> simp [List.count_replicate] <;> omega

theorem Band.residue (ht : Band A N B 1 1) (hr : n%6 = m%6)
    (hc : Band A N B (n/6) (m/6)) : Band A N (11*B) n m := by
  unfold Band at *
  simp only [mul_one] at ht
  have hp := Nat.mul_le_mul_right (n%6) ht.1
  have hq := Nat.mul_le_mul_right (n%6) ht.2
  rw [Nat.add_mul] at hp hq
  have hb : B * (n%6) ≤ B*5 := Nat.mul_le_mul_left _ (by omega)
  have he (k x : ℕ) : k*x = 6*(k*(x/6)) + k*(x%6) := by
    rw [mul_left_comm 6 k,← Nat.mul_add,Nat.div_add_mod]
  rw [he A n,he N m,← hr]
  omega

end
end Burau4.Compass
