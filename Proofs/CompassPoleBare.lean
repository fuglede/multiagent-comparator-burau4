import Proofs.CompassPolePattern

/-! Without intervening factors the only remaining triples have odd exponent and six label orders. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


def triple (i k j l r m : ℤ) := generator i k*(generator j l*generator r m)

theorem spelled (i k j l r m : ℤ) :
    Spells [(i,k),(j,l),(r,m)] (triple i k j l r m) := by
  simpa only [mul_one,triple] using Spells.step i k H.one_mem
    (.step j l H.one_mem (.step r m H.one_mem .start))

theorem bare_tone {i j r k l m : ℤ} (hl : Signed k l) (hm : Signed k m)
    (h : accepts (vec (triple i k j l r m))) :
    tone k (datum i k) + tone k (datum j l)*parity k + tone k (datum r m) = 0 := by
  have a := quiet_gen i (show Signed k k from .inl rfl)
  have b := quiet_gen j hl
  have c := quiet_gen r hm
  have t := ((reads_gen i k).mul ((reads_gen j l).mul (reads_gen r m))).check h
  have e := tone_zero (a.mul (b.mul c)) t
  rw [tone_join a,tone_join b,show (join (datum j l) (datum r m)).e = 1 by
    change parity l * parity m = _
    rw [parity_eq hl,parity_eq hm,square_sign (signs k)],
    show (datum r m).e = parity k from parity_eq hm,mul_one,← add_assoc] at e
  exact e

theorem Near.rate_eq {i : ℤ} (e : Near i) (k : ℤ) : (i/2)*rate i k = -k := by
  rcases e with rfl|rfl <;> norm_num [rate]

theorem Far.rate_eq {i : ℤ} (e : Far i) (k : ℤ) : (i/2)*rate i k = 2*k := by
  rcases e with rfl|rfl <;> norm_num [rate]

theorem inner_parity {i j r k l m : ℤ} (hk : k ≠ 0) (hl : Signed k l) (hm : Signed k m)
    (p : Pattern i k j l r m) (h : accepts (vec (triple i k j l r m))) :
    parity k = -1 ∧ i/2 + r/2 = j/2 := by
  have u := bare_tone hl hm h
  rcases signs k with e|e
  · have f (i l : ℤ) (hs : Signed k l) : tone k (datum i l) = -2*((i/2)*rate i l) := by
      simp [tone,datum,block,parity_eq hs,e]; ring
    rw [f _ _ (.inl rfl),f _ _ hl,f _ _ hm,e] at u
    rcases p with ⟨a,b,c,rfl,rfl⟩|⟨a,b,c,rfl,rfl⟩|⟨a,b,c,rfl,rfl⟩ <;>
      rw [a.rate_eq,b.rate_eq,c.rate_eq] at u <;> omega
  · simp [tone,datum,block,parity_eq hl,parity_eq hm,e] at u
    exact ⟨e,by omega⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
