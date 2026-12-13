import Proofs.CompassMismatchDecode

/-! Two positive letters at zero followed in reading order by arbitrarily many negative letters on rising levels. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Mismatch
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation
noncomputable section

def stair (n : ℕ) : Parity.Letter := (2+n,true)
def stairs : ℕ → Walk
  | 0 => [(0,false),(0,false)]
  | n+1 => stair n::stairs n

def row (n : ℕ) : Entry := ⟨⟨⟨0,n+1⟩,2,n+1⟩,2⟩

theorem level (n : ℕ) : Parity.orient false (disp (stair (n+1)) (stair n))= -1 := by
  simp [Parity.orient,disp,power,sign,stair]

theorem steps (n : ℕ) :
    (row n).update false (stair (n+1)) (stair n)=row (n+1) := by
  have t : changeDir (stair (n+1)) (stair n)=false := by simp [changeDir,stair,Crest.flip]
  rw [Entry.update,t,level]
  simp [row,DepthScan.Record.push,DepthScan.Counter.advance,weight,stair]

theorem staircase (n : ℕ) : read false (stair n) (stairs n)=some (row n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stairs,read,ih]
    simp [steps,level,
      show changeDir (stair (n+1)) (stair n)=false by simp [changeDir,stair,Crest.flip]]
    simp [row,DepthScan.Counter.allows,Entry.pass]

theorem stairs_unique (n : ℕ) {w : Walk} (a : succeeds false w=true)
    (e : output (Y (stairs (n+1)))=output (Y w)) : stairs (n+1)=w :=
  unique (by rw [stairs,check,staircase]; rfl) a e



theorem matched (n : ℕ) :
    DepthScan.compute false (stair n) (stairs n)=some ⟨0,n+1⟩ :=
  (checked (staircase n)).1.compute

theorem depth_only_fails (n : ℕ) (l : 4≤n) :
    DepthScan.passes false (stairs (n+1))=false := by
  rw [stairs,DepthScan.passes]
  apply Bool.eq_false_iff.mpr
  intro g
  obtain ⟨r,h⟩ := Option.isSome_iff_exists.mp g
  obtain ⟨f,x,y,_⟩ := DepthScan.inspect_sound h
  have t := (checked (staircase n)).1
  have p := x.trans t.plus.symm
  have m := y.trans t.minus.symm
  have z := Option.some.inj (f.symm.trans t.compute)
  have s : r.pass=true := by
    cases n with
    | zero => omega
    | succ i =>
      rw [stairs,DepthScan.inspectWalk] at h
      cases j : DepthScan.inspectWalk false (stair i) (stairs i) with
      | none => simp [j] at h
      | some o =>
        simp [j] at h
        obtain ⟨⟨_,u⟩,rfl⟩ := h
        exact u
  simp [DepthScan.Record.pass,p,m,z,row] at s
  omega
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Mismatch
