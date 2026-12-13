import Proofs.CompassPivotExchange

/-! A potential kernel always gives an exchange with exactly three more P letters than Q letters. -/
namespace Burau4.Compass.Pivot
open Polynomial Matrix
noncomputable section


def near (w : List Bool) := w.count true = w.count false + 3

variable {w : List Bool}

theorem near.data (h : near w) :
    Closed w ∧ w.length % 2 = 1 ∧ w.length = 2*w.count false + 3 ∧ high w = w.count false + 2 := by
  have := counts w
  unfold near at h
  unfold Closed high
  omega

theorem near.seam_of_exchange (h : near w) (he : exchange w) :
    pencil w = Match.lift (w.count false + 1) seam := by
  obtain ⟨k,hk⟩ := exchange_iff_seam.mp he
  have hh : pencil w ^ 2 = scalar (k*2+2) := by
    rw [hk,Match.lift,smul_pow,← pow_mul,pow_two,seam_squared,scalar,scalar,
      ← mul_smul,← pow_add]
  have hg := Ray.forced_scalar h.data.1 hh
  rw [hg] at hh
  have ht := congrArg (fun Z : PM => (Z 0 0).natDegree) hh
  simp [scalar] at ht
  have := h.data.2.2.2
  rwa [show w.count false + 1 = k by omega]

theorem near.square (h : near w) (he : exchange w) : Square w := by
  obtain ⟨hc,ho,_,hh⟩ := h.data
  refine ⟨hc,by omega,?_⟩
  rw [h.seam_of_exchange he,Match.lift,smul_pow,← pow_mul,pow_two,seam_squared,scalar,scalar,
    ← mul_smul,← pow_add,show (w.count false+1)*2+2 = high w * 2 by omega]

theorem exchange_join {l r : List Bool} (he : pencil (false::l) = pencil (true::r)) :
    exchange (join true l r) := by
  intro d
  exact (join_iff true l r d).mpr (sameLine_of_scale (congrArg (Match.lift 0) he) d)

theorem near_join {l r : List Bool} (hl : (false::l).Perm (true::r)) : near (join true l r) := by
  have hh := hl.count_eq true
  have hu := hl.length_eq
  have hv := count_back r
  have hw := counts (join true l r)
  have he : (join true l r).length = r.length + (l.length+1) := by simp [join,back]
  have hp : (join true l r).count true = (back r).count true + (l.count true + 1) := by simp [join]
  simp only [List.length_cons,List.count_cons_self,List.count_cons_of_ne (by decide : false ≠ true)] at hh hu
  unfold near
  omega

theorem near_exchange (hf : ¬ Faithful) :
    ∃ w, near w ∧ exchange w := by
  rw [faithful_iff_disjoint] at hf
  push Not at hf
  obtain ⟨l,r,he⟩ := hf
  let L := r ++ (true::l)
  let R := l ++ (false::r)
  have hp : (false::L).Perm (true::R) :=
    (List.isRotated_append (l := false::r) (l' := true::l)).perm
  have hg : pencil (false::L) = pencil (true::R) := by
    change pencil ((false::r)++(true::l)) = pencil ((true::l)++(false::r))
    rw [pencil_append,pencil_append,he]

  exact ⟨_,near_join hp,exchange_join hg⟩

end
end Burau4.Compass.Pivot
