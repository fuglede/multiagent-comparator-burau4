import Proofs.CompassCuspFrames

/-! A connector invisible to both finite line tests. -/
namespace Burau4.Compass.Cusp
open Polynomial Matrix
noncomputable section

open Ray (Cmd width word)

def linkWord : List Bool := [false,false,false,false,false,true]

def sample (a b : ℕ) : List Cmd :=
  [.grow true a,.fixed false,.fixed false,.fixed false,.fixed false,.fixed false,.fixed true,
   .grow false b]

theorem finite_match : Ray.flat (sample 1 1) ∧ Nine.finish 8 linkWord = 0 := by
  exact ⟨rfl,rfl⟩

theorem sample_apart {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : apart (sample a b) := by
  let y := shift false (shift false (shift false (shift false (shift false (shift true
    (seed false b))))))
  change reduced [seed true a,y] ∧ [seed true a,y] ≠ []
  refine ⟨⟨?_,List.isChain_cons_cons.mpr ⟨?_,by simp⟩⟩,by simp⟩
  · intro x hx
    simp at hx
    rcases hx with rfl|rfl
    · simp [seed,ha.ne']
    · simp [y,shift,seed,hb.ne']
  · change (seed true 1).label ≠ (shift false (shift false (shift false (shift false
      (shift false (shift true (seed false 1))))))).label
    decide +kernel

theorem sample_full {a b : ℕ} (u v : List Bool)
    (ha : u.length + 10 + v.length < 3*a) (hb : u.length + 10 + v.length < 3*b) :
    Ray.Full (pencil (u ++ expand (sample a b) ++ v)) := by
  apply framed_full (sample_apart (by omega) (by omega))
  intro d m hm
  rw [show width (sample a b) = 10 by simp [width,sample,word,Ray.slots]]
  simp [sample] at hm
  rcases hm with ⟨_,rfl⟩|⟨_,rfl⟩ <;> omega

theorem sample_word (a b : ℕ) :
    expand (sample a b) = List.replicate (3*a) true ++ linkWord ++ List.replicate (3*b) false := by
  simp [expand,sample,Ray.shortWord,linkWord]

end
end Burau4.Compass.Cusp
