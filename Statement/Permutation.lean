import Statement

/-! The action of the four-strand Artin presentation on strand labels. -/

namespace Burau4

open Gen

/-- The adjacent transposition associated with an Artin generator. -/
def genPermutation : Gen → Equiv.Perm (Fin 4)
  | s1 => Equiv.swap 0 1
  | s2 => Equiv.swap 1 2
  | s3 => Equiv.swap 2 3

/-- The permutation of the four strands of an Artin braid. -/
def permutation : Braid →* Equiv.Perm (Fin 4) :=
  lift genPermutation (by decide) (by decide) (by decide)

@[simp] theorem permutation_sigma (g : Gen) :
    permutation (sigma g) = genPermutation g :=
  lift_sigma _ _ _ _ _

end Burau4
