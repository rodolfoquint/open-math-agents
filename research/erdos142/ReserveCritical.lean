import ReserveSize

/-!
# A second occupancy constraint from coloring all of the critical set

A proper k-coloring of a deletion extends to a proper (k+1)-coloring by
assigning a fresh label to the deleted point. With a qk-label reserve,
failed augmentation therefore implies qk|S|≤(k+1)|M| as well as
q(|S|−1)≤|M|. Both are consequences of simultaneous replacement.
-/
namespace Erdos142Palette
open Finset

theorem color_with_extra_label {k : ℕ} {S : Finset ℕ} (x : ℕ)
    {g : ℕ → Fin k} (hg : Proper (S.erase x) g) : ∃ f : ℕ → Fin (k+1), Proper S f := by
  let f (v : ℕ) := if v=x then Fin.last k else (g v).castSucc
  refine ⟨f,?_⟩
  rintro a d hd sub ⟨i,mono⟩
  have left : a ∈ triple a d := by simp [triple]
  have middle : a+d ∈ triple a d := by simp [triple]
  by_cases hi : i=Fin.last k
  · have fixed (v : ℕ) (hv : v ∈ triple a d) : v=x := by
      by_contra neq
      have eq : (g v).castSucc = Fin.last k := by simpa [f,neq,hi] using mono v hv
      exact Fin.castSucc_ne_last (g v) eq
    have l := fixed a left
    have m := fixed (a+d) middle
    omega
  · have away (v : ℕ) (hv : v ∈ triple a d) : v≠x := by
      rintro rfl
      exact hi (by simpa [f] using (mono v hv).symm)
    have first : (g a).castSucc = i := by simpa [f,away a left] using mono a left
    apply hg a d hd (fun v hv => mem_erase.mpr ⟨away v hv,sub hv⟩)
    refine ⟨g a,?_⟩
    intro v hv
    apply Fin.castSucc_injective
    exact (by simpa [f,away v hv] using mono v hv : (g v).castSucc = i).trans first.symm

theorem full_critical_bound {q k : ℕ} {M S : Finset ℕ} (dis : Disjoint M S)
    (hs : S.Nonempty) (palette : k+1 ≤ q*k)
    (colorM : ∃ c : ℕ → Fin q × Fin k, Proper M c)
    (critical : ∀ x ∈ S, ∃ g : ℕ → Fin k, Proper (S.erase x) g)
    (fail : ¬ Augments (Fin q × Fin k) M S) : (q*k)*S.card ≤ (k+1)*M.card := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨g,hg⟩ := critical x hx
  obtain ⟨f,hf⟩ := color_with_extra_label x hg
  obtain ⟨c,hc⟩ := colorM
  simpa using reserve_bound dis (Subset.refl S) hc (r:=k+1) (by omega) (by simpa using palette) hf fail

theorem critical_interval_bound {q k n : ℕ} {M S : Finset ℕ} (dis : Disjoint M S)
    (within : M ∪ S ⊆ Icc 1 n) (hs : S.Nonempty)
    (colorM : ∃ c : ℕ → Fin q × Fin k, Proper M c)
    (critical : ∀ x ∈ S, ∃ g : ℕ → Fin k, Proper (S.erase x) g)
    (fail : ¬ Augments (Fin q × Fin k) M S) : (q+1)*(S.card-1)+1 ≤ n := by
  have h := critical_deletion_bound dis hs colorM critical fail
  have sum := card_le_card within
  rw [card_union_of_disjoint dis,Nat.card_Icc] at sum
  have pos := card_pos.mpr hs
  rw [Nat.add_mul,one_mul]
  omega

end Erdos142Palette
