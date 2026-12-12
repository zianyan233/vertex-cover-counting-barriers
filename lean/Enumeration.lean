import Mathlib

/-! Identities for the independent verification by labeled extensions. -/
open Finset
open scoped Classical
namespace Enumeration
variable {α β : Type} [DecidableEq α] [DecidableEq β]

-- Group equal contributions by a code for the prefix. For the application,
-- a relabeling of a prefix permutes the choices of extensions bijectively.
omit [DecidableEq α] in
theorem group_prefixes (S : Finset α) (code : α → β) (extend : α → ℕ)
    (contribution : β → ℕ) (h : ∀ G ∈ S, extend G = contribution (code G)) :
    ∑ G ∈ S, extend G = ∑ c ∈ S.image code,
      (S.filter (fun G => code G = c)).card * contribution c := by
  rw [← sum_fiberwise_of_maps_to (g := code) (t := S.image code)
    (fun _ he => mem_image_of_mem _ he) extend]
  refine sum_congr rfl fun c _ => ?_
  rw [← smul_eq_mul,← sum_const]
  refine sum_congr rfl fun G hg => ?_
  obtain ⟨hs,hc⟩ := mem_filter.mp hg
  rw [h G hs,hc]

-- I records the independent vertex sets. Appending a vertex whose set
-- of non-neighbors is A preserves all old sets. A set using the new
-- vertex has its remaining vertices in A.
noncomputable def alpha (I : Finset α → Prop) (S : Finset α) : ℕ :=
  (S.powerset.filter I).sup Finset.card

def addVertex (I : Finset α → Prop) (v : α) (A X : Finset α) : Prop :=
  if v ∈ X then I (X.erase v) ∧ X.erase v ⊆ A else I X

omit [DecidableEq α] in
lemma alpha_le (I : Finset α → Prop) (S : Finset α) (n : ℕ) :
    alpha I S ≤ n ↔ ∀ X ⊆ S, I X → X.card ≤ n := by
  simp [alpha]

lemma old (I : Finset α → Prop) {v : α} {S : Finset α} (hv : v ∉ S) (A : Finset α) :
    alpha (addVertex I v A) S = alpha I S := by
  have h : S.powerset.filter (addVertex I v A) = S.powerset.filter I := by
    ext X
    by_cases hs : X ⊆ S
    · have hx : v ∉ X := fun he => hv (hs he)
      simp [addVertex,hx]
    · simp [hs]
  simp only [alpha,h]

theorem next (I : Finset α → Prop) (he : I ∅) {v : α} {S : Finset α}
    (hv : v ∉ S) (A : Finset α) :
    alpha (addVertex I v A) (insert v S) = max (alpha I S) (1 + alpha I (S ∩ A)) := by
  apply le_antisymm
  · rw [alpha_le]
    intro X hx hi
    unfold addVertex at hi
    split at hi
    · rename_i h
      have hs : X.erase v ⊆ S ∩ A := subset_inter (by grind) hi.2
      have hc := (alpha_le I (S ∩ A) _).mp le_rfl _ hs hi.1
      rw [card_erase_of_mem h] at hc
      omega
    · have hc := (alpha_le I S _).mp le_rfl X (by grind) hi
      omega
  · rw [max_le_iff]
    have h := (alpha_le (addVertex I v A) (insert v S) _).mp le_rfl
    constructor
    · rw [alpha_le]
      intro X hx hi
      have hxv : v ∉ X := fun hh => hv (hx hh)
      exact h X (by grind) (by simp [addVertex,hxv,hi])
    · have upper (X : Finset α) (hx : X ⊆ S ∩ A) (hi : I X) :
          X.card + 1 ≤ alpha (addVertex I v A) (insert v S) := by
        have hxv : v ∉ X := by grind
        have hi' : addVertex I v A (insert v X) := by
          simp [addVertex,hxv,hi]; grind
        simpa [hxv] using h (insert v X) (by grind) hi'
      have pos := upper ∅ (empty_subset _) he
      have ub : alpha I (S ∩ A) ≤ alpha (addVertex I v A) (insert v S)-1 := by
        rw [alpha_le]
        intro X hx hi
        have := upper X hx hi; omega
      omega

theorem last_two (I : Finset α → Prop) (he : I ∅) {v w : α} {S : Finset α}
    (hv : v ∉ S) (hw : w ∉ S) (hne : w ≠ v) (A B : Finset α) (hb : v ∉ B) (join : Bool) :
    alpha (addVertex (addVertex I v A) w (if join then B else insert v B))
      (insert w (insert v S)) =
      let t := max (max (alpha I S) (1+alpha I (S ∩ A))) (1+alpha I (S ∩ B))
      if join then t else max t (2+alpha I (S ∩ (A ∩ B))) := by
  have hi : addVertex I v A ∅ := by simp [addVertex,he]
  rw [next _ hi (show w ∉ insert v S by simp [hw,hne]),next _ he hv]
  have hvs : v ∉ S ∩ B := by simp [hv]
  have h₁ : insert v S ∩ B = S ∩ B := by ext; simp; grind
  have h₂ : insert v S ∩ insert v B = insert v (S ∩ B) := by ext; simp; grind
  have h₃ : S ∩ B ∩ A = S ∩ (A ∩ B) := by ext; simp; tauto
  cases join
  · simp only [Bool.false_eq_true,if_false,h₂,next _ he hvs,h₃]
    omega
  · simp only [if_true,h₁,old I hvs]
#print axioms group_prefixes
#print axioms next
#print axioms last_two
end Enumeration
