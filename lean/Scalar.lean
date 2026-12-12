import Bipartite

/-!
After summing over labeled graphs, the colouring multiplicity becomes a
binomial convolution. This proves the diagonal algorithm for the scalar count.
-/
open Finset
open scoped Classical
noncomputable section
namespace VC.Wave
variable {V C U W : Labels} {G : Graph} {k : ℕ} {T : BT}

def delta (n : ℕ) : ℤ :=
  if n = 2*(n/2) then table n (n/2) 0 - recover table n (n/2) else 0

lemma delta_zero : delta 0 = 1 := by
  have hc := all_graphs (V := range 0) (k := 0) (by simp)
  rw [algorithm_correct 0 _ (by simp) 0 _ (empty_subset _)] at hc
  simp at hc
  simp [delta,recover,hc]

lemma total (V : Labels) : ∑ G ∈ (V.powersetCard 2).powerset, weight V G = delta V.card := by
  unfold weight delta
  split
  · let k := V.card/2
    let f := fun x => (-1:ℤ)^x * table V.card k x
    unfold alt
    rw [sum_comm]
    calc
      _ = ∑ X ∈ V.powerset, f X.card := by
        refine sum_congr rfl fun X hx => ?_
        rw [← mul_sum]
        exact congrArg (fun z => (-1:ℤ)^X.card * z)
          (algorithm_correct V.card V rfl k X (mem_powerset.mp hx))
      _ = _ := by
        rw [sum_powerset_apply_card f,← add_sum_erase _ _ (show 0 ∈ range (V.card+1) by simp)]
        simp [f,k,recover]
  · simp

lemma marked_total (rules : BipRules T) (hn : V.card = 2*k) :
    (∑ G ∈ (V.powersetCard 2).powerset, ∑ C ∈ V.powerset,
      if Proper V G C then weight V G else 0) =
    V.card.choose k • colourSum T k k k := by
  rw [sum_comm]
  have each (C : Labels) (hc : C ∈ V.powerset) :
      (∑ G ∈ (V.powersetCard 2).powerset, if Proper V G C then weight V G else 0) =
      if C.card = k then colourSum T k k k else 0 := by
    rw [mem_powerset] at hc
    split
    · rename_i he
      have hfilter : ((V.powersetCard 2).powerset.filter fun G => Proper V G C) =
          (cross C (V \ C)).powerset := by
        ext G
        simp only [cross,union_sdiff_of_subset hc,mem_filter,mem_powerset,Proper,CV,
          Finset.subset_iff]
        grind
      rw [← sum_filter,hfilter]
      have hh := bipEuler_correct rules (show Disjoint C (V \ C) from disjoint_sdiff) k
      rw [bipEuler,union_sdiff_of_subset hc,card_sdiff_of_subset hc,he,hn,
        show 2*k-k=k by omega] at hh
      simp_rw [weight_even hn]
      exact hh
    · rename_i hne
      refine sum_eq_zero fun G hg => ?_
      split
      · rename_i hp
        by_contra hw
        have := balanced (support (mem_powerset.mp hg) hw).1 hc hp
        omega
      · rfl
  rw [sum_congr rfl each,← sum_filter,sum_const,
    show (V.powerset.filter fun C => C.card = k) = V.powersetCard k by ext; simp,
    card_powersetCard]

lemma split_total (hu : U ⊆ V) :
    (∑ G ∈ (V.powersetCard 2).powerset, if ClosedCut V G U then weight V G else 0) =
    delta U.card * delta (V.card - U.card) := by
  let W := V \ U
  have hw : W ⊆ V := sdiff_subset
  have hd : Disjoint U W := disjoint_sdiff
  have hfilter : ((V.powersetCard 2).powerset.filter fun G => ClosedCut V G U) =
      (U.powersetCard 2 ∪ W.powersetCard 2).powerset := by
    ext G
    simp only [mem_powerset,mem_filter,ClosedCut,Finset.subset_iff,mem_powersetCard,mem_union,W]
    grind
  have he : Disjoint (U.powersetCard 2) (W.powersetCard 2) := by
    rw [disjoint_left] at hd ⊢
    intro e he₁ he₂
    obtain ⟨h₁,hc⟩ := mem_powersetCard.mp he₁
    have h₂ := (mem_powersetCard.mp he₂).1
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < e.card by omega)
    exact hd (h₁ hv) (h₂ hv)
  rw [← sum_filter,hfilter,split_sum _ _ he,← card_sdiff_of_subset hu,← total U,← total (V \ U),
    sum_mul]
  refine sum_congr rfl fun G hg => ?_
  rw [mul_sum]
  refine sum_congr rfl fun H hh => ?_
  have h := weight_mul hd (mem_powerset.mp hg) (mem_powerset.mp hh)
  rw [show U ∪ W = V from union_sdiff_of_subset hu] at h
  exact h

theorem convolution (rules : BipRules T) (k : ℕ) :
    (2*k).choose k • colourSum T k k k =
    ∑ i ∈ range (2*k+1), (2*k).choose i • (delta i * delta (2*k-i)) := by
  let V := range (2*k)
  have hn : V.card = 2*k := card_range _
  have h := marked_total rules hn
  rw [hn] at h
  rw [← h,sum_congr rfl (fun G hg => unmark (mem_powerset.mp hg)),sum_comm,
    sum_congr rfl (fun U hu => split_total (mem_powerset.mp hu))]
  rw [sum_powerset_apply_card (x := V) (fun i => delta i * delta (V.card-i)),hn]

def middle (D : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ ((range (n+1)).erase 0).erase n, n.choose i • (D i * D (n-i))

theorem scalar_step (rules : BipRules T) (hk : 0 < k) :
    2 * delta (2*k) = (2*k).choose k • colourSum T k k k - middle delta (2*k) := by
  rw [convolution rules,← add_sum_erase _ _ (show 0 ∈ range (2*k+1) by simp),
    ← add_sum_erase _ _ (show 2*k ∈ (range (2*k+1)).erase 0 by simp [hk.ne'])]
  simp [middle,delta_zero]
  ring

theorem diagonal_correct (rules : BipRules T) (D : ℕ → ℤ) (base : D 0 = 1)
    (odd : ∀ n, n ≠ 2*(n/2) → D n = 0)
    (step : ∀ k, 0 < k → 2 * D (2*k) =
      (2*k).choose k • colourSum T k k k - middle D (2*k)) (n : ℕ) :
    D n = delta n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · rw [hz,base,delta_zero]
    by_cases he : n = 2*(n/2)
    · generalize hk : n/2 = k at he
      have hm : middle D n = middle delta n := by
        refine sum_congr rfl fun i hi => ?_
        simp only [mem_erase,mem_range] at hi
        rw [ih i (by omega), ih (n-i) (by omega)]
      have h := step k (by omega)
      rw [← he,hm,he,← scalar_step rules (by omega)] at h
      rw [he]; omega
    · rw [odd n he,delta,if_neg he]

theorem diagonal_count (hn : V.card = 2*k) :
    count V k ∅ = delta (2*k) + recover table (2*k) k := by
  rw [algorithm_correct (2*k) V hn k ∅ (empty_subset _)]
  simp [delta]

#print axioms convolution
#print axioms scalar_step
#print axioms diagonal_correct
#print axioms diagonal_count
end VC.Wave
