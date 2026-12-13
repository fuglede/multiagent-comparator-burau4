import Proofs.CompassJets

/-! A block ending in two steps modulo three can pair with any
previous block. Divide out one X and restrict to the common plane. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

abbrev Plane := Matrix (Fin 2) (Fin 2) ℤ

def rail : Matrix (Fin 3) (Fin 2) ℤ := !![1,0;-1,0;0,1]

def singleM : Fin 4 → Plane :=
  ![!![-1,0;-1,0],!![1,0;0,0],!![0,0;1,0],!![-1,0;-1,0]]

def pairM : Fin 4 → Plane :=
  ![!![0,1;0,1],!![1,-1;1,0],!![-1,0;0,-1],!![0,1;-1,1]]

private theorem head_plane (j : Fin 4) :
    headM j * rail = rail * singleM j := by fin_cases j <;> decide

private theorem double_plane (j : Fin 4) :
    (tailM j + headM j * nextTwo) * rail = rail * pairM j := by fin_cases j <;> decide

theorem pair_factor (n m : ℕ) (hm : kind m = 2) :
    ∃ B, run n * run m = (X : ℤ[X]) • B ∧ const B * rail = rail * pairM (kind n) := by
  obtain ⟨hn,hl,_⟩ := run_data n
  obtain ⟨hk,_,he⟩ := run_data m
  have hh (j : Fin 4) : headM j * headM 2 = 0 := by fin_cases j <;> decide
  obtain ⟨B,hB,hc⟩ := factor (A := run n * run m) (by rw [map_mul,hn,hk,hm,hh])
  refine ⟨B,hB,?_⟩
  rw [hc,linear_mul,hn,hk,hm,hl,he hm,double_plane]

inductive Tile
  | one (n : ℕ)
  | two (n k : ℕ)
  deriving DecidableEq

def bits : Tile → List Bool
  | .one n => block n
  | .two n k => block n ++ block (3*k+2)

def loss : Tile → ℕ
  | .one _ => 0
  | .two _ _ => 1

def small : Tile → Plane
  | .one n => singleM (kind n)
  | .two n _ => pairM (kind n)

def Realizes (l : List Bool) (k : ℕ) (A : Plane) : Prop :=
  ∃ B, pencil l * base = (X^k : ℤ[X]) • (base * B) ∧ const B * rail = rail * A

theorem tile (b : Tile) : Realizes (bits b) (loss b) (small b) := by
  cases b with
  | one n =>
    exact ⟨run n,by simp [bits,loss,run_eq],by rw [(run_data n).1,head_plane]; rfl⟩
  | two n k =>
    have hh : kind (3*k+2) = 2 := by simp [kind,Nat.add_mod]
    obtain ⟨B,hb,he⟩ := pair_factor n _ hh
    refine ⟨B,?_,he⟩
    rw [bits,pencil_append,mul_assoc,run_eq,← mul_assoc,run_eq,mul_assoc,hb,
      mul_smul_comm,loss,pow_one]

theorem Realizes.join {l r : List Bool} {a b : ℕ} {A B : Plane}
    (h : Realizes l a A) (g : Realizes r b B) : Realizes (l++r) (a+b) (A*B) := by
  obtain ⟨C,hC,e⟩ := h
  obtain ⟨D,hD,f⟩ := g
  refine ⟨C*D,?_,?_⟩
  · rw [pencil_append,mul_assoc,hD,mul_smul_comm,← mul_assoc,hC,smul_mul_assoc,
      mul_assoc,← mul_smul,← pow_add,add_comm]
  · rw [map_mul,Matrix.mul_assoc,f,← Matrix.mul_assoc,e,Matrix.mul_assoc]

end
end Burau4.Compass
