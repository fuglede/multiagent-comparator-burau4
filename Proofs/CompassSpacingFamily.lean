import Proofs.CompassSpacingDecode

/-! Arbitrary strings on two adjacent signed levels, and a comparison with the leading-coefficient scan. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Spacing
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath
noncomputable section

def neighboring (b : Bool) (i : ℤ) (w : Walk) :=
  ∀ p ∈ w, p.1=i+(if p.2 then Parity.orient b 1 else 0)

variable {b : Bool} {v w : Walk} {i : ℤ}

theorem neighboring.accepted (g : neighboring b i w) : accepts b w=true := by
  apply constant 0
  rintro u p q r rfl
  have x := g p (by simp)
  have y := g q (by simp)
  rw [disp,x,y]
  cases b <;> cases a : p.2 <;> cases c : q.2 <;>
    simp [changeDir,Crest.flip,Parity.orient,sign,power,a,c]

theorem neighboring.unique (g : neighboring b i v) (a : succeeds b w=true)
    (e : output (Y v)=output (Y w)) : v=w := Spacing.unique g.accepted a e

theorem sample (n : ℕ) : neighboring false 0 (DepthScan.sample n) := by
  intro p h
  simp [DepthScan.sample,powerTail] at h
  rcases h with e|⟨_,e⟩ <;> subst p <;> rfl

theorem sample_depth (n : ℕ) :
    DepthScan.compute false (1,true) ((1,true)::powerTail (0,false) (n+1))=some ⟨1,n+1⟩ := by
  have f (m : ℕ) : DepthScan.compute false (0,false) (powerTail (0,false) (m+1))=some ⟨1,m+1⟩ := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [power_succ _ (m+1),DepthScan.compute,ih]
      simp [DepthScan.Counter.advance,DepthScan.Counter.allows,Parity.orient,disp,
        power,changeDir,Crest.flip]
  cases n with
  | zero => rfl
  | succ n =>
    rw [power_succ _ (n+1),DepthScan.compute,DepthScan.compute,f]
    simp [DepthScan.Counter.advance,DepthScan.Counter.allows,Parity.orient,disp,
      sign,power,changeDir,Crest.flip]



theorem power_entry (n : ℕ) :
    Mismatch.read false (0,false) (powerTail (0,false) (n+1))=
      some ⟨⟨⟨1,n+1⟩,n+2,0⟩,1⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [power_succ _ (n+1),Mismatch.read,ih]
    simp [Entry.pass,Entry.update,DepthScan.Record.push,DepthScan.Record.pass,
      DepthScan.Counter.advance,DepthScan.Counter.allows,Mismatch.weight,
      Parity.orient,disp,power,changeDir,Crest.flip]

theorem sample_mismatch (n : ℕ) (g : 5≤n) :
    Mismatch.check false (DepthScan.sample n)=false := by
  obtain _|_|n := n
  · omega
  · omega
  rw [DepthScan.sample,power_succ _ (n+1),Mismatch.check,Mismatch.read,
    Mismatch.read,power_entry]
  simp [Entry.pass,Entry.update,DepthScan.Record.push,DepthScan.Record.pass,
      DepthScan.Counter.advance,DepthScan.Counter.allows,Mismatch.weight,
      Parity.orient,disp,sign,power,changeDir,Crest.flip]
  omega

theorem unbounded (n : ℕ) (g : 5≤n) :
    Mismatch.check false (DepthScan.sample n)=false ∧
    ∀ w, succeeds false w=true → output (Y (DepthScan.sample n))=output (Y w) →
      DepthScan.sample n=w :=
  ⟨sample_mismatch n g,fun _ a e => (sample n).unique a e⟩
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Spacing
