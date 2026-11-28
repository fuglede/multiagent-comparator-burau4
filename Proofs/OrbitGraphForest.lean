import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Injectivity of locally injective graph maps to a forest. -/
namespace Burau4.OrbitGraph

open SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {K : SimpleGraph W}

private theorem map_path_of_forest (f : G →g K) (hforest : K.IsAcyclic)
    (hlocal : ∀ v, Set.InjOn f (G.neighborSet v))
    {u v : V} (p : G.Walk u v) (hp : p.IsPath) : (p.map f).IsPath := by
  induction p with
  | nil => exact Walk.IsPath.nil
  | @cons u v w hadj p ih =>
    have htail := ih hp.of_cons
    have hu := (Walk.cons_isPath_iff hadj p).mp hp |>.2
    apply htail.cons
    intro hmem
    have he := hforest.eq_snd_of_adj_start htail (f.map_adj hadj.symm) hmem
    cases p with
    | nil =>
      exact (f.map_adj hadj).ne (by simpa [Walk.snd] using he)
    | @cons v x w hnext q =>
      have he' : f u = f x := by simpa using he
      have hux : u = x := hlocal v hadj.symm hnext he'
      exact hu (by simp [hux])

/-- A locally injective graph homomorphism from a connected graph into a
forest is injective on vertices. -/
theorem injective_of_forest (f : G →g K) (hconnected : G.Connected)
    (hforest : K.IsAcyclic) (hlocal : ∀ v, Set.InjOn f (G.neighborSet v)) :
    Function.Injective f := by
  classical
  intro u v he
  let p := (hconnected u v).some.toPath
  have hm := map_path_of_forest f hforest hlocal p.val p.property
  by_contra hne
  have hpos : 0 < (p.val.map f).length := by
    rw [Walk.length_map]
    exact Nat.pos_of_ne_zero fun h => hne ((p.property.nil_iff_eq).mp (Walk.length_eq_zero_iff.mp h))
  have hzero : (p.val.map f).length = 0 :=
    Walk.length_eq_zero_iff.mpr ((hm.nil_iff_eq).mpr he)
  omega

end Burau4.OrbitGraph
