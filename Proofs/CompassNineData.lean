import Proofs.CompassLineCriteria
import Mathlib.Algebra.QuadraticAlgebra.Defs

/-! The orbit of the P axis at a primitive third root of unity.
The representatives and dual rows have constant pairing two. -/
namespace Burau4.Compass.Nine
noncomputable section

abbrev K := QuadraticAlgebra ℤ (-1) (-1)
def z : K := ⟨0,1⟩
abbrev V := K × K × K
abbrev I := Fin 9

def tr (x : K) : ℤ := 2*x.re - x.im

def scale (s : K) (v : V) : V := (s*v.1,s*v.2.1,s*v.2.2)
def inner (f v : V) : K := f.1*v.1 + f.2.1*v.2.1 + f.2.2*v.2.2

def act (d : Bool) (v : V) : V :=
  let (a,b,c) := v
  if d then ((-1-z)*(a+b)-z*c,z*a,b)
  else ((-1-z)*(a+c)-b,z*c,a)

def pull (d : Bool) (f : V) : V :=
  let (a,b,c) := f
  if d then ((-1-z)*a+z*b,(-1-z)*a+c,-z*a)
  else ((-1-z)*a+c,-a,(-1-z)*a+z*b)

/-- The derivative of the step multiplied by the variable. -/
def changeCol (d : Bool) (v : V) : V :=
  let (a,b,c) := v
  if d then (-z*(a+b+c),z*a,0) else (-z*(a+c),z*c,0)

def rep : I → V :=
  ![(1,-z,z),(0,1+z,-1),(0,0,-1-z),(0,z,0),(1,0,0),
    (-z,-1,0),(-1,0,-z),(-z,-1-z,1),(1,-1-z,1+z)]

def row : I → V :=
  ![(1+z,1+z,-1),(1+z,-z,-1),(1+z,1+z,2*z),(-z,-2-2*z,-z),
    (2,-z,1+z),(1+z,-1,-1),(-1,1+z,1+z),(1+z,1+z,1+z),(-z,-1,-z)]

def move : Bool → I → I
  | true => ![0,2,4,6,5,7,3,8,1]
  | false => ![1,3,5,4,6,2,7,0,8]

def factor : Bool → I → K
  | true => ![-1,-1,-1,-1,-z,-1,-1,-1,1+z]
  | false => ![-1,-1,-1,-z,1+z,1+z,-1,-1,-z]

def invFactor (d : Bool) (i : I) : K :=
  let x := factor d i
  ⟨x.re - x.im,-x.im⟩

def cost : Bool → I → ℤ
  | true => ![0,1,4,1,3,2,5,5,3]
  | false => ![1,3,3,0,1,-1,2,-1,4]

def state : List Bool → I
  | [] => 0
  | d :: r => move d (state r)

def total : List Bool → ℤ
  | [] => 0
  | d :: r => total r + cost d (state r)

theorem table (d : Bool) (i : I) :
    factor d i * invFactor d i = 1 ∧
    act d (rep i) = scale (factor d i) (rep (move d i)) ∧
    pull d (row (move d i)) = scale (factor d i) (row i) ∧
    tr (invFactor d i * inner (row (move d i)) (changeCol d (rep i))) = cost d i := by
  cases d <;> fin_cases i <;> decide

end
end Burau4.Compass.Nine
