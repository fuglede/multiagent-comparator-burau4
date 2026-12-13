import Proofs.CompassBandSlide

/-! A label outside the interval [0,1] costs at most twice its distance in stable letters. -/
namespace Burau4.Compass.Signal.Band
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


local notation "emb" => TurnCollection.embed

theorem positive_step {g : G} {n : ℕ} (h : Collected g n) :
    Collected (g * emb crossGen) (n+1) := by
  rw [crossGen,← SE,← mul_assoc]
  exact h.cross.edgeStep

theorem negative_step {g : G} {n : ℕ} (h : Collected g n) :
    Collected (g * (emb crossGen)⁻¹) (n+1) := by
  have hs : TurnCollection.S⁻¹ = TurnCollection.S := (mul_eq_one_iff_eq_inv'.mp SS).symm
  have he : TurnCollection.edge⁻¹ = TurnCollection.edge := (mul_eq_one_iff_eq_inv'.mp EE).symm
  rw [crossGen,← SE,mul_inv_rev,hs,he,← mul_assoc]
  exact h.edgeStep.cross

theorem travel {g : G} {n : ℕ} (h : Collected g n) (i : ℤ) :
    Collected (g * (emb crossGen)^i) (n + i.natAbs) := by
  induction i using Int.induction_on with
  | zero => simpa
  | succ i ih =>
    rw [zpow_add_one,← mul_assoc,show n + (↑i+1 : ℤ).natAbs = n+(i:ℤ).natAbs+1 by omega]
    exact positive_step ih
  | pred i ih =>
    rw [zpow_sub_one,← mul_assoc,show n + (-↑i-1 : ℤ).natAbs = n+(-↑i:ℤ).natAbs+1 by omega]
    exact negative_step ih

theorem nearby {g : G} {n : ℕ} (h : Collected g n) (k d : ℤ) (hd : d = 0 ∨ d = 1) :
    Collected (g * ((emb crossGen)^(-d) * a^k * (emb crossGen)^d)) n := by
  rcases hd with rfl|rfl
  · simpa using h.power k
  · have hs : TurnCollection.S⁻¹ = TurnCollection.S := (mul_eq_one_iff_eq_inv'.mp SS).symm
    have he : TurnCollection.edge⁻¹ = TurnCollection.edge := (mul_eq_one_iff_eq_inv'.mp EE).symm
    rw [zpow_neg_one,zpow_one,crossGen,← SE,mul_inv_rev,hs,he]
    rw [mul_assoc _ (a^k),← mul_assoc (a^k),pass,mul_assoc,← mul_assoc TurnCollection.S,← mul_assoc TurnCollection.S,SS,one_mul]
    simpa only [mul_assoc] using (h.edgeStep.power (-k)).edgeStep

def distance (i : ℤ) : ℕ := if i ≤ 0 then i.natAbs else (i-1).natAbs

theorem cost_step {g : G} {n : ℕ} (h : Collected g n) (i k : ℤ) :
    Collected (g * ((emb crossGen)^(-i) * a^k * (emb crossGen)^i))
      (n+2*distance i) := by
  have hd : ∃ d : ℤ, (d = 0 ∨ d = 1) ∧ distance i = (i-d).natAbs := by
    by_cases h : i ≤ 0
    · exact ⟨0,Or.inl rfl,by simp [distance,h]⟩
    · exact ⟨1,Or.inr rfl,by simp [distance,h]⟩
  obtain ⟨d,hde,hd⟩ := hd
  have he := travel (nearby (travel h (-(i-d))) k d hde) (i-d)
  rw [Int.natAbs_neg,← hd] at he
  rw [show -i = -(i-d) + -d by omega,zpow_add,
    show (emb crossGen)^i = (emb crossGen)^d * (emb crossGen)^(i-d) by
      rw [← zpow_add]; congr 1; omega,show n+2*distance i = n+distance i+distance i by omega]
  simpa only [mul_assoc] using he


def radius : Walk → ℕ
  | [] => 0
  | (i,_)::l => distance i + radius l

theorem collect_plain (w : Walk) {g : G} {n : ℕ} (h : Collected g n) :
    Collected (g * emb (exchange (plain w))) (n + 2*radius w) := by
  induction w generalizing g n with
  | nil => simpa [plain,radius] using h
  | cons p w ih =>
    obtain ⟨i,_|_⟩ := p
    · simp only [plain,map_mul,map_zpow,exchange_a,exchange_b,radius]
      rw [← mul_assoc,show n + 2*(distance i + radius w) = n + 2*distance i + 2*radius w by omega]
      apply ih
      simpa only [zpow_one,axisGen,a] using cost_step h i 1
    · simp only [plain,map_mul,map_zpow,map_inv,exchange_a,exchange_b,radius]
      rw [← mul_assoc,show n + 2*(distance i + radius w) = n + 2*distance i + 2*radius w by omega]
      apply ih
      simpa only [zpow_neg_one,axisGen,a] using cost_step h i (-1)

theorem radius_bound {w : Walk} (hn : w ≠ []) (hr : FreeGroup.IsReduced w)
    (h : run w = 1) (m r : ℤ) : 5 ≤ radius (slide m r (label w)) := by
  obtain ⟨hne,hk⟩ := shifted_kernel hn hr h m r
  have hc : Collected (emb (shiftWord m r w)) (2*radius (slide m r (label w))) := by
    simpa [shiftWord] using collect_plain (slide m r (label w)) TurnCollection.start
  have hh : rep (emb (shiftWord m r w)) = 1 := by
    rw [ReflectionWords.extendedFolded_inl]
    exact (NormalizedReflectionFrame.rho_eq_one_iff _).mp hk
  have he := collected_bound hc hh
    (fun e => hne (SemidirectProduct.inl_injective (e.trans (map_one emb).symm)))
  omega
end
end Burau4.Compass.Signal.Band
