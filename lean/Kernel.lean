import Active

/-!
A family of strict interior instances. There are r cliques ("slots").
The distinguished one has two vertices a,b, each with prescribed
non-neighbors. Other edges between slots may be arbitrary subject
to the two specified independent sets A,B.
-/
open Finset
open scoped Classical
noncomputable section
namespace VC.Wave

def Stable (G : Graph) (A : Labels) : Prop := ∀ e ∈ G, ¬ e ⊆ A

structure Slots (V : Labels) (G : Graph) (A B : Labels) (a b r : ℕ)
    (slot mate : ℕ → ℕ) : Prop where
  valid : G ⊆ V.powersetCard 2
  subA : A ⊆ V
  subB : B ⊆ V
  memA : a ∈ A
  memB : b ∈ B
  disj : Disjoint A B
  sizeA : A.card = r
  sizeB : B.card = r
  strict : 2*r < V.card
  sta : Stable G A
  stb : Stable G B
  guardA : ∀ v ∈ V, v ∉ A → ({a,v} : Labels) ∈ G
  guardB : ∀ v ∈ V, v ∉ B → ({b,v} : Labels) ∈ G
  bound : ∀ v ∈ V, slot v < r
  special : ∀ v ∈ V, slot v = 0 ↔ v = a ∨ v = b
  clique : ∀ v ∈ V, ∀ w ∈ V, slot v = slot w → v ≠ w → ({v,w} : Labels) ∈ G
  mates : ∀ v ∈ V, mate v ∈ V ∧ slot (mate v) = slot v ∧ mate v ≠ v

namespace Slots
variable {V A B S : Labels} {a b r : ℕ} {G : Graph} {slot mate : ℕ → ℕ}
    (h : Slots V G A B a b r slot mate)
include h

lemma inject (hs : S ⊆ V) (hi : Stable G S) : Set.InjOn slot ↑S := by
  intro v hv w hw he
  by_contra hn
  exact hi _ (h.clique v (hs hv) w (hs hw) he hn)
    (insert_subset_iff.mpr ⟨hv,singleton_subset_iff.mpr hw⟩)

lemma sides (hs : S ⊆ V) (hi : Stable G S) (hr : r ≤ S.card) : S = A ∨ S = B := by
  have sub : S.image slot ⊆ range r := by
    intro j hj
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (h.bound _ (hs hv))
  have eq := eq_of_subset_of_card_le sub (by rw [card_range,card_image_of_injOn (h.inject hs hi)]; exact hr)
  have hp : 0 < r := by rw [← h.sizeA]; exact card_pos.mpr ⟨a,h.memA⟩
  obtain ⟨v,hv,he⟩ := mem_image.mp (show 0 ∈ S.image slot by rw [eq]; exact mem_range.mpr hp)
  rcases (h.special v (hs hv)).mp he with rfl|rfl
  · left
    refine eq_of_subset_of_card_le ?_ (h.sizeA.le.trans hr)
    intro w hw
    by_contra hn
    exact hi _ (h.guardA _ (hs hw) hn) (by grind)
  · right
    refine eq_of_subset_of_card_le ?_ (h.sizeB.le.trans hr)
    intro w hw
    by_contra hn
    exact hi _ (h.guardB _ (hs hw) hn) (by grind)

lemma test {X : Labels} (hx : X ⊆ V) :
    Feasible V G (V.card-r) X ↔ X ⊆ A ∨ X ⊆ B := by
  have hrv := card_le_card h.subA
  have ha := h.sizeA
  constructor
  · rintro ⟨D,hd,hk,hdx,hc⟩
    have hi : Stable G (V \ D) := by
      intro e he hs
      obtain ⟨v,hv,hvd⟩ := hc e he
      exact (mem_sdiff.mp (hs hv)).2 hvd
    have hh := h.sides sdiff_subset hi (by rw [card_sdiff_of_subset hd]; omega)
    rw [disjoint_left] at hdx; grind
  · have lift (T : Labels) (ht : T ⊆ V) (hs : Stable G T) (he : T.card = r)
        (hx' : X ⊆ T) : Feasible V G (V.card-r) X := by
      refine ⟨V \ T,sdiff_subset,by rw [card_sdiff_of_subset ht,he],
        disjoint_sdiff.symm.mono_right hx',?_⟩
      intro e he'
      obtain ⟨v,hv,hvt⟩ := not_subset.mp (hs e he')
      exact ⟨v,hv,mem_sdiff.mpr ⟨(mem_powersetCard.mp (h.valid he')).1 hv,hvt⟩⟩
    exact fun hh => hh.elim (lift A h.subA h.sta h.sizeA) (lift B h.subB h.stb h.sizeB)

theorem negative : alt V G (V.card-r) = -1 := by
  have step (X) (hx : X ∈ V.powerset) :
      (-1:ℤ)^X.card * bit (Feasible V G (V.card-r) X) =
      (if X ⊆ A then (-1:ℤ)^X.card else 0) + (if X ⊆ B then (-1:ℤ)^X.card else 0) -
      (if X = ∅ then 1 else 0) := by
    have hd := disjoint_left.mp h.disj
    have eq : X ⊆ A → X ⊆ B → X = ∅ := by intro h₁ h₂; grind
    rw [h.test (mem_powerset.mp hx)]
    by_cases he : X = ∅
    · simp [he,bit]
    by_cases ha : X ⊆ A <;> by_cases hb : X ⊆ B <;>
      simp [ha,hb,he,bit]
    grind
  have ha : V.powerset.filter (fun X => X ⊆ A) = A.powerset := by
    have := h.subA; ext; simp; grind
  have hb : V.powerset.filter (fun X => X ⊆ B) = B.powerset := by
    have := h.subB; ext; simp; grind
  unfold alt
  rw [sum_congr rfl step,sum_sub_distrib,sum_add_distrib,← sum_filter,← sum_filter,ha,hb,
    sum_powerset_neg_one_pow_card_of_nonempty (show A.Nonempty from ⟨_,h.memA⟩),
    sum_powerset_neg_one_pow_card_of_nonempty (show B.Nonempty from ⟨_,h.memB⟩)]
  simp

-- The labels assigned zero in any feasible half-integral assignment
-- form S. Their neighbors must be assigned one (encoded by 2).
theorem strict_expansion (hs : S ⊆ V) (hi : Stable G S) (hne : S.Nonempty)
    (T : Labels) (hT : ∀ v ∈ S, ∀ w ∈ V, ({v,w} : Labels) ∈ G → w ∈ T) :
    S.card < T.card := by
  have hn := h.strict
  have ha := h.sizeA
  have hb := h.sizeB
  by_cases hsa : a ∈ S
  · have ha' : S ⊆ A := by
      intro w hw
      by_contra h'
      exact hi _ (h.guardA _ (hs hw) h') (by grind)
    have sub : V \ A ⊆ T := fun w hw =>
      hT a hsa w (mem_sdiff.mp hw).1 (h.guardA w (mem_sdiff.mp hw).1 (mem_sdiff.mp hw).2)
    have := card_le_card sub
    rw [card_sdiff_of_subset h.subA] at this
    have := card_le_card ha'; omega
  by_cases hsb : b ∈ S
  · have hb' : S ⊆ B := by
      intro w hw
      by_contra h'
      exact hi _ (h.guardB _ (hs hw) h') (by grind)
    have sub : V \ B ⊆ T := fun w hw =>
      hT b hsb w (mem_sdiff.mp hw).1 (h.guardB w (mem_sdiff.mp hw).1 (mem_sdiff.mp hw).2)
    have := card_le_card sub
    rw [card_sdiff_of_subset h.subB] at this
    have := card_le_card hb'; omega
  have hm : Set.InjOn mate ↑S := by
    intro v hv w hw he
    exact h.inject hs hi hv hw (by rw [← (h.mates v (hs hv)).2.1,he,(h.mates w (hs hw)).2.1])
  have sm : S.image mate ⊆ T := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    obtain ⟨hc,he,hne'⟩ := h.mates v (hs hv)
    exact hT v hv _ hc (h.clique _ (hs hv) _ hc he.symm hne'.symm)
  have sa : a ∈ V := h.subA h.memA
  have sb : b ∈ V := h.subB h.memB
  have ex : ∃ w ∈ T, slot w = 0 := by
    obtain ⟨v,hv⟩ := hne
    by_cases h₁ : v ∈ A
    · have h₂ := disjoint_left.mp h.disj h₁
      exact ⟨b,hT v hv b sb (by rw [pair_comm]; exact h.guardB v (hs hv) h₂),
        (h.special b sb).mpr (Or.inr rfl)⟩
    exact ⟨a,hT v hv a sa (by rw [pair_comm]; exact h.guardA v (hs hv) h₁),
      (h.special a sa).mpr (Or.inl rfl)⟩
  rw [← card_image_of_injOn hm]
  apply card_lt_card
  refine ⟨sm,fun hsub => ?_⟩
  obtain ⟨w,hw,he⟩ := ex
  obtain ⟨v,hv,rfl⟩ := mem_image.mp (hsub hw)
  rw [(h.mates _ (hs hv)).2.1] at he
  have := (h.special _ (hs hv)).mp he
  grind

-- Encode half-integral values by doubling them. Any feasible assignment
-- whose cost is at most that of all halves must be identically one.
theorem unique_half (z : ℕ → ℕ)
    (cover : ∀ v w, ({v,w} : Labels) ∈ G → 2 ≤ z v + z w)
    (cost : ∑ v ∈ V, z v ≤ V.card) : ∀ v ∈ V, z v = 1 := by
  let Z := V.filter fun v => z v = 0
  let T := V.filter fun v => 2 ≤ z v
  have est : V.card + T.card ≤ (∑ v ∈ V, z v) + Z.card := by
    have e (v : ℕ) (_hv : v ∈ V) :
        1 + (if 2 ≤ z v then 1 else 0) ≤ z v + (if z v = 0 then 1 else 0) := by
      split_ifs <;> omega
    have hh := sum_le_sum e
    rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter] at hh
    simpa [Z,T] using hh
  have hzero : Z = ∅ := by
    by_contra hn
    have hi : Stable G Z := by
      intro e he hs
      obtain ⟨v,w,_,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp (h.valid he)).2
      have hv := (mem_filter.mp (hs (show v ∈ ({v,w} : Labels) by simp))).2
      have hw := (mem_filter.mp (hs (show w ∈ ({v,w} : Labels) by simp))).2
      have := cover v w he; omega
    have ex := h.strict_expansion (filter_subset _ _) hi (nonempty_iff_ne_empty.mpr hn) T
      (fun v hv w hw e => mem_filter.mpr ⟨hw,by
        have := (mem_filter.mp hv).2; have := cover v w e; omega⟩)
    change Z.card < T.card at ex
    omega
  have htwo : T = ∅ := card_eq_zero.mp (by rw [hzero,card_empty] at est; omega)
  intro v hv
  have hz : z v ≠ 0 := fun h' => (notMem_empty v) (hzero ▸ (show v ∈ Z from mem_filter.mpr ⟨hv,h'⟩))
  have ht : ¬ 2 ≤ z v := fun h' => (notMem_empty v) (htwo ▸ (show v ∈ T from mem_filter.mpr ⟨hv,h'⟩))
  omega

#print axioms negative
#print axioms strict_expansion
#print axioms unique_half
end Slots
end VC.Wave
