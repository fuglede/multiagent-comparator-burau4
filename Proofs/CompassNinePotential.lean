import Proofs.CompassNineSpectrum

/-! A potential on the subsets of the nine points. The certificate is
checked one edge at a time. Its entries are shortest path distances
with zero terminal cost and edge costs given by the two inequalities. -/
namespace Burau4.Compass.Nine
noncomputable section

def flag (b : Bool) : ℤ := if b then 1 else 0

def factorAt (s : ℤ) : ℤ := if s = 1 ∨ s = 8 then 4 else 3

def gain (s : ℤ) : ℤ :=
  if s = 0 ∨ s = 9 then 0 else if 3 ≤ s ∧ s ≤ 6 then 6 else 4

private def pick (a b c : Bool) (x0 x1 x2 x3 x4 x5 x6 x7 : ℤ) : ℤ :=
  cond c (cond b (cond a x7 x6) (cond a x5 x4)) (cond b (cond a x3 x2) (cond a x1 x0))

def phi (a b c d e f g h i : Bool) : ℤ :=
  -(pick g h i
    (pick d e f
      (pick a b c 0 0 0 0 0 0 0 0)
      (pick a b c 0 0 0 0 0 0 0 0)
      (pick a b c 0 0 0 0 0 0 6 0)
      (pick a b c 0 0 0 0 12 0 9 0)
      (pick a b c 0 1 0 0 0 0 3 0)
      (pick a b c 0 12 0 0 0 0 0 0)
      (pick a b c 0 12 0 3 9 6 0 0)
      (pick a b c 0 3 3 0 6 12 0 0))
    (pick d e f
      (pick a b c 0 0 0 0 0 0 9 0)
      (pick a b c 0 0 0 0 0 0 0 0)
      (pick a b c 0 0 0 0 0 0 0 0)
      (pick a b c 0 0 0 0 0 0 0 0)
      (pick a b c 0 3 0 0 0 0 3 0)
      (pick a b c 0 0 0 0 0 0 0 3)
      (pick a b c 15 12 6 3 15 9 18 3)
      (pick a b c 6 3 3 0 6 0 9 0))
    (pick d e f
      (pick a b c 0 10 0 0 0 6 0 0)
      (pick a b c 0 15 0 0 0 12 0 0)
      (pick a b c 0 6 0 0 6 0 0 0)
      (pick a b c 0 9 0 0 9 6 6 0)
      (pick a b c 1 24 12 9 0 18 0 3)
      (pick a b c 18 27 21 15 12 21 21 6)
      (pick a b c 12 21 12 12 3 12 3 6)
      (pick a b c 21 27 24 18 27 24 24 13))
    (pick d e f
      (pick a b c 0 6 0 0 3 9 0 0)
      (pick a b c 0 9 0 0 3 15 0 6)
      (pick a b c 0 3 0 0 0 0 0 0)
      (pick a b c 0 3 0 0 6 9 3 0)
      (pick a b c 3 18 6 3 9 15 3 3)
      (pick a b c 12 21 15 9 12 21 21 11)
      (pick a b c 12 21 6 12 3 12 12 0)
      (pick a b c 15 15 21 6 21 7 20 20))
    (pick d e f
      (pick a b c 0 1 0 0 0 0 3 0)
      (pick a b c 0 6 6 0 0 0 0 0)
      (pick a b c 0 0 0 0 0 0 0 0)
      (pick a b c 0 0 0 0 0 6 9 0)
      (pick a b c 0 18 0 0 0 9 0 0)
      (pick a b c 0 18 0 12 0 12 0 0)
      (pick a b c 9 12 0 0 6 3 0 0)
      (pick a b c 0 12 0 0 0 18 0 0))
    (pick d e f
      (pick a b c 0 0 0 0 0 0 3 0)
      (pick a b c 0 0 0 0 0 0 0 0)
      (pick a b c 0 0 0 0 0 0 0 0)
      (pick a b c 0 0 0 0 3 6 0 0)
      (pick a b c 3 9 0 0 0 9 0 3)
      (pick a b c 0 12 0 0 0 6 0 0)
      (pick a b c 15 18 12 0 15 18 12 0)
      (pick a b c 15 9 9 0 15 10 3 0))
    (pick d e f
      (pick a b c 2 24 0 9 15 18 0 15)
      (pick a b c 6 27 0 12 12 21 0 6)
      (pick a b c 0 18 0 3 0 12 0 0)
      (pick a b c 0 21 0 6 12 15 0 0)
      (pick a b c 15 36 0 21 18 30 6 15)
      (pick a b c 18 39 9 24 15 33 15 16)
      (pick a b c 9 30 0 15 12 27 0 7)
      (pick a b c 12 33 9 16 24 25 0 12))
    (pick d e f
      (pick a b c 21 27 9 15 27 33 15 21)
      (pick a b c 18 24 6 12 24 30 12 14)
      (pick a b c 18 27 0 9 30 27 3 5)
      (pick a b c 21 24 3 0 33 28 1 0)
      (pick a b c 27 45 15 21 33 39 21 23)
      (pick a b c 24 33 12 16 33 32 14 24)
      (pick a b c 36 45 18 21 36 39 12 24)
      (pick a b c 33 30 17 12 37 48 24 0)))

def edges (a b c d e f g h i : Bool) : Prop :=
  let s := flag a + flag b + flag c + flag d + flag e + flag f + flag g + flag h + flag i
  let v := -2*flag a + 2*flag b + flag c + flag e - flag f + flag g - 2*flag h + 3*flag i
  let need := phi a b c d e f g h i + gain s
  need ≤ factorAt s * (s - 9*flag a) + 36*flag a + phi a i b g c e d f h ∧
  need ≤ factorAt s * (3*v - s) + 36*(1 - flag i) + phi h a f b d c e g i

instance (a b c d e f g h i : Bool) : Decidable (edges a b c d e f g h i) := by
  unfold edges
  infer_instance

theorem certificate : ∀ a b c d e f g h i, edges a b c d e f g h i := by
  decide +kernel

end
end Burau4.Compass.Nine
