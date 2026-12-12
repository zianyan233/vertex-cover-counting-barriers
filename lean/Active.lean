import Scalar

/-! The strict interior correction can be restricted to graphs in
which at least twice the witness size many vertices are active. -/
open Finset
open scoped Classical
noncomputable section
namespace VC.Wave
variable {V X R : Labels} {G H : Graph} {k : ℕ}

def active (V : Labels) (G : Graph) (k : ℕ) : Labels :=
  V.filter fun v => Feasible V G k {v}

lemma in_active (hx : X ⊆ V) (hf : Feasible V G k X) : X ⊆ active V G k := by
  intro v hv
  obtain ⟨D,hd,hk,hx',hc⟩ := hf
  exact mem_filter.mpr ⟨hx hv,D,hd,hk,hx'.mono_right (singleton_subset_iff.mpr hv),hc⟩

lemma inactive_covered (hR : R = active V G k) {D : Labels}
    (hd : D ⊆ V) (hk : D.card ≤ k) (hc : CV G D) : V \ R ⊆ D := by
  intro v hv
  by_contra hm
  have hf : Feasible V G k {v} := ⟨D,hd,hk,by simp [hm],hc⟩
  exact (mem_sdiff.mp hv).2 (hR.symm ▸ mem_filter.mpr ⟨(mem_sdiff.mp hv).1,hf⟩)

lemma induce_active (hG : G ⊆ V.powersetCard 2) (hR : R = active V G k)
    (hk : (V \ R).card ≤ k) (hx : X ⊆ R) :
    Feasible V G k X ↔ Feasible R (G ∩ R.powersetCard 2) (k-(V \ R).card) X := by
  have hr : R ⊆ V := hR ▸ filter_subset _ _
  constructor
  · rintro ⟨D,hd,hk',hx',hc⟩
    have hs := inactive_covered hR hd hk' hc
    refine ⟨D ∩ R,inter_subset_right,?_,hx'.mono_left inter_subset_left,?_⟩
    · rw [show D ∩ R = D \ (V \ R) by grind,card_sdiff_of_subset hs]; omega
    · exact restrict_cv inter_subset_right (fun e he => hc e (mem_inter.mp he).1)
  · rintro ⟨D,hd,hk',hx',hc⟩
    refine ⟨D ∪ V \ R,by grind,(card_union_le _ _).trans (by omega),?_,?_⟩
    · rw [disjoint_left] at hx' ⊢; grind
    · intro e he
      obtain ⟨hv,hc'⟩ := mem_powersetCard.mp (hG he)
      by_cases hs : e ⊆ R
      · exact cv_mono subset_union_left hc e
          (mem_inter.mpr ⟨he,mem_powersetCard.mpr ⟨hs,hc'⟩⟩)
      obtain ⟨v,hv',hvr⟩ := not_subset.mp hs
      exact ⟨v,hv',by grind⟩

theorem active_bound (hG : G ⊆ V.powersetCard 2) (ha : alt V G k ≠ 0) :
    2*(V.card-k) ≤ (active V G k).card := by
  by_contra! hsmall
  apply ha
  by_cases h : Feasible V G k ∅
  · let R := active V G k
    have hr : R ⊆ V := filter_subset _ _
    obtain ⟨D,hd,hk,_,hc⟩ := h
    have hi := (card_le_card (inactive_covered (R := R) rfl hd hk hc)).trans hk
    have sub : R.powerset ⊆ V.powerset := powerset_mono.mpr hr
    unfold alt
    rw [← sum_subset sub (by
      intro X hx hxr
      have hn : ¬ Feasible V G k X := fun hh =>
        hxr (mem_powerset.mpr (in_active (mem_powerset.mp hx) hh))
      simp [bit,hn])]
    have hz : 2*(k-(V \ R).card) < R.card := by
      have := card_sdiff_of_subset hr
      change (R.card < _) at hsmall
      omega
    have hcan := cancellation (G := G ∩ R.powersetCard 2) inter_subset_right hz
    rw [← hcan]
    refine sum_congr rfl fun X hx => ?_
    rw [induce_active hG rfl hi (mem_powerset.mp hx)]
  · refine sum_eq_zero fun X _ => ?_
    have hn : ¬ Feasible V G k X := by
      rintro ⟨D,hd,hk,_,hc⟩
      exact h ⟨D,hd,hk,by simp,hc⟩
    simp [bit,hn]

def keep (V : Labels) (k : ℕ) (G : Graph) := 2*(V.card-k) ≤ (active V G k).card

lemma keep_down (hs : G ⊆ H) (h : keep V k H) : keep V k G := by
  refine h.trans (card_le_card ?_)
  intro v hv
  obtain ⟨hx,D,hd,hk,hy,hc⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hx,D,hd,hk,hy,fun e he => hc e (hs he)⟩

def candidates (V : Labels) (k : ℕ) := (V.powersetCard 2).powerset.filter (keep V k)
def interior (V : Labels) (k : ℕ) := ∑ G ∈ candidates V k, alt V G k

-- Every retained node viewed as a graph with undecided edges absent belongs
-- to candidates. At each edge depth its present-edge set identifies the node.
theorem prefix_bound {α : Type} (nodes : Finset α) (p : α → ℕ) (edges : α → Graph)
    (unique : Set.InjOn (fun i => (p i,edges i)) ↑nodes)
    (valid : ∀ i ∈ nodes, p i ≤ V.card.choose 2 ∧ edges i ⊆ V.powersetCard 2 ∧
      keep V k (edges i)) :
    nodes.card ≤ (V.card.choose 2 + 1) * (candidates V k).card := by
  have hs : nodes.image (fun i => (p i,edges i)) ⊆
      (range (V.card.choose 2+1)) ×ˢ candidates V k := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨hp,he,hk⟩ := valid i hi
    exact mem_product.mpr ⟨mem_range.mpr (by dsimp; omega),
      mem_filter.mpr ⟨mem_powerset.mpr he,hk⟩⟩
  simpa [card_image_of_injOn unique,card_product] using card_le_card hs

theorem interior_correct (V : Labels) (k : ℕ) :
    interior V k = table V.card k 0 - recover table V.card k := by
  have hsub : candidates V k ⊆ (V.powersetCard 2).powerset := filter_subset _ _
  unfold interior
  rw [sum_subset hsub (by
    intro G hg hg'
    by_contra h
    exact hg' (mem_filter.mpr ⟨hg,active_bound (mem_powerset.mp hg) h⟩))]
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
      simp [f,recover]

#print axioms active_bound
#print axioms keep_down
#print axioms prefix_bound
#print axioms interior_correct

-- Numerical dynamic program. D is indexed by the number of vertices:
-- its even entries are the corrections, with odd entries zero.
theorem main_correct {T : BT} (rules : BipRules T)
    (D : ℕ → ℤ) (base : D 0 = 1)
    (odd : ∀ n, n ≠ 2*(n/2) → D n = 0)
    (step : ∀ b, 0 < b → 2 * D (2*b) =
      (2*b).choose b • colourSum T b b b - middle D (2*b))
    (Z : ℕ → ℕ → ℕ → ℤ)
    (pos : ∀ w b x, x ≤ w → Z (w+1) b (x+1) = advance Z w b x)
    (zero : ∀ m b, Z m b 0 = recover Z m b +
      (if m < 2*b then interior (range m) b else if m = 2*b then D m else 0))
    (n : ℕ) : ∀ b x, x ≤ n → Z n b x = table n b x := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro b
    have seed (x) (hx : x ≤ n) (hp : x ≠ 0) : Z n b x = table n b x := by
      cases n with
      | zero => omega
      | succ w =>
        cases x with
        | zero => contradiction
        | succ y =>
          rw [pos w b y (by omega),table,if_neg (Nat.succ_ne_zero _)]
          simp only [Nat.succ_ne_zero,if_false,Nat.succ_sub_succ_eq_sub,Nat.sub_zero,advance]
          refine sum_congr rfl fun j hj => ?_
          rw [mem_range] at hj
          rw [ih (w-j) (by omega) (b-j) y (by omega)]
    intro x hx
    rcases eq_or_ne x 0 with rfl|hp
    · have eq : recover Z n b = recover table n b := by
        unfold recover
        congr 1
        refine sum_congr rfl fun s hs => ?_
        simp only [mem_erase,mem_range] at hs
        rw [seed s (by omega) hs.1]
      rw [zero,eq]
      split
      · rw [interior_correct,card_range]; ring
      split
      · rename_i hn
        rw [diagonal_correct rules D base odd step,hn]
        simp [delta]
      · rw [add_zero]
        conv_rhs => rw [table,if_pos rfl,if_neg (show ¬ n ≤ 2*b by omega)]
        unfold recover
        congr 1
        refine sum_congr rfl fun s hs => ?_
        rw [if_neg (mem_erase.mp hs).1]
    · exact seed x hx hp

#print axioms main_correct
end VC.Wave
