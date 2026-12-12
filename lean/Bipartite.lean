import Diagonal
/-! Count graphs lying in a specified complete bipartite host, including
constraints on both sides. All bases here are powers of two. -/
open Finset
open scoped Classical
noncomputable section
namespace VC.Wave
variable {A B C X Y J : Labels} {v k : ℕ} {G : Graph}

def cross (A B : Labels) : Graph :=
  ((A ∪ B).powersetCard 2).filter fun e => Hits A e ∧ Hits B e

lemma cross_sub (A B) : cross A B ⊆ (A ∪ B).powersetCard 2 := filter_subset _ _

lemma cross_comm (A B) : cross A B = cross B A := by
  ext; simp [cross,union_comm A B,and_comm]

lemma cross_mem (hd : Disjoint A B) {e : Labels} :
    e ∈ cross A B ↔ ∃ a ∈ A, ∃ b ∈ B, e = {a,b} := by
  rw [disjoint_left] at hd
  constructor
  · intro h
    obtain ⟨h,⟨a,ha,hA⟩,b,hb,hB⟩ := mem_filter.mp h
    have hne : a ≠ b := by grind
    refine ⟨a,hA,b,hB,?_⟩
    symm
    exact eq_of_subset_of_card_le (by grind)
      (by rw [(mem_powersetCard.mp h).2,card_eq_two.mpr ⟨a,b,hne,rfl⟩])
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨by grind,card_eq_two.mpr
      ⟨a,b,by grind,rfl⟩⟩,⟨a,by simp,ha⟩,b,by simp,hb⟩

lemma cross_split (hd : Disjoint (A ∪ C) B) (hac : Disjoint A C) :
    cross (A ∪ C) B = cross A B ∪ cross C B ∧ Disjoint (cross A B) (cross C B) := by
  have ha := hd.mono_left subset_union_left
  have hc := hd.mono_left subset_union_right
  constructor
  · ext e
    rw [cross_mem hd,mem_union,cross_mem ha,cross_mem hc]; grind
  · rw [disjoint_left]
    intro e he he'
    obtain ⟨a,h₁,b,h₂,rfl⟩ := (cross_mem ha).mp he
    have h := (mem_filter.mp he').2.1
    rw [disjoint_left] at hac hc
    simp [Hits] at h
    grind

lemma cross_star (hd : Disjoint ({v} : Labels) B) : cross {v} B = star v B := by
  ext; simp [cross_mem hd,star,eq_comm]

lemma cross_size (hd : Disjoint A B) : (cross A B).card = A.card * B.card := by
  induction A using Finset.induction_on with
  | empty => simp [cross,Hits]
  | @insert v A hv ih =>
    rw [show insert v A = {v} ∪ A by simp] at hd ⊢
    obtain ⟨hs,hx⟩ := cross_split hd (by simp [hv])
    obtain ⟨hdv,hda⟩ := disjoint_union_left.mp hd
    rw [hs,card_union_of_disjoint hx,ih hda,cross_star hdv]
    have hcard : (star v B).card = B.card := by
      unfold star
      apply card_image_of_injOn
      intro a ha b hb he
      simp only [Finset.mem_coe] at ha hb
      change ({v,a} : Labels) = {v,b} at he
      have : a ∈ ({v,b} : Labels) := he ▸ (show a ∈ ({v,a} : Labels) by simp)
      simp at hdv this; grind
    rw [hcard,card_union_of_disjoint (by simp [hv] : Disjoint ({v} : Labels) A),
      card_singleton]; ring

def bc (A B : Labels) (k : ℕ) (X Y : Labels) : ℤ :=
  ∑ G ∈ (cross A B).powerset, bit (Feasible (A ∪ B) G k (X ∪ Y))

lemma bc_comm (A B X Y : Labels) (k : ℕ) : bc A B k X Y = bc B A k Y X := by
  rw [bc,bc,cross_comm,union_comm A B,union_comm X Y]

theorem bc_all (hd : Disjoint A B) (hk : min A.card B.card ≤ k) :
    bc A B k ∅ ∅ = (2:ℤ)^(A.card*B.card) := by
  have ok (G) (hg : G ∈ (cross A B).powerset) : Feasible (A ∪ B) G k (∅ ∪ ∅) := by
    rw [mem_powerset] at hg
    rcases min_le_iff.mp hk with h|h
    · exact ⟨A,subset_union_left,h,by simp,fun _ he => (mem_filter.mp (hg he)).2.1⟩
    · exact ⟨B,subset_union_right,h,by simp,fun _ he => (mem_filter.mp (hg he)).2.2⟩
  unfold bc bit
  rw [sum_congr rfl (g := fun _ => (1:ℤ)) (fun G hg => if_pos (ok G hg))]
  simp [card_powerset,cross_size hd]

lemma bc_remove (hd : Disjoint A B) (hj : J ⊆ B) :
    cross A B = cross A J ∪ cross A (B \ J) ∧
    Disjoint (cross A J) (cross A (B \ J)) := by
  have eq := union_sdiff_of_subset hj
  have h : Disjoint (J ∪ B \ J) A := by rw [eq]; exact hd.symm
  have r := cross_split h disjoint_sdiff
  rw [eq,cross_comm B A,cross_comm J A,cross_comm (B \ J) A] at r
  exact r

theorem bc_step (hd : Disjoint (insert v A) B) (hv : v ∉ A)
    (hx : X ⊆ A) (Y : Labels) (k : ℕ) :
    bc (insert v A) B k (insert v X) Y =
    ∑ J ∈ (B \ Y).powerset, if J.card ≤ k then
      (2:ℤ)^(A.card * J.card) * bc A (B \ J) (k-J.card) X Y else 0 := by
  have hvb : v ∉ B := by simp at hd; exact hd.1
  have hda : Disjoint A B := hd.mono_left (subset_insert _ _)
  have hsplit := cross_split (A := {v}) (C := A) (B := B) (by simpa using hd) (by simp [hv])
  rw [cross_star (by simp [hvb]),singleton_union] at hsplit
  have hy : (B \ Y).powerset = B.powerset.filter (fun J => Disjoint J Y) := by
    ext; simp [disjoint_left]; grind
  unfold bc
  rw [hsplit.1,split_sum _ _ hsplit.2,star_sum _ _ hvb,insert_union,insert_union,hy,sum_filter]
  refine sum_congr rfl fun J hj => ?_
  rw [mem_powerset] at hj
  obtain ⟨hu,hdi⟩ := bc_remove hda hj
  rw [hu,split_sum _ _ hdi]
  have hdj := hda.mono_right hj
  have hrem : (A ∪ B) \ J = A ∪ B \ J := by
    rw [disjoint_left] at hdj; grind
  have hf (F) (hF : F ∈ (cross A J).powerset) :
      F ⊆ (A ∪ B).powersetCard 2 \ ((A ∪ B) \ J).powersetCard 2 := by
    intro e he
    have h := mem_powerset.mp hF he
    have hs := (cross_sub A J) h
    obtain ⟨u,hue,huj⟩ := (mem_filter.mp h).2.2
    exact mem_sdiff.mpr ⟨powersetCard_mono (union_subset_union (Subset.refl _) hj) hs,
      fun h' => (mem_sdiff.mp ((mem_powersetCard.mp h').1 hue)).2 huj⟩
  have eq (F) (hF : F ∈ (cross A J).powerset) (R) (hR : R ∈ (cross A (B \ J)).powerset) :
      bit (Feasible (insert v (A ∪ B)) (star v J ∪ (F ∪ R)) k (insert v (X ∪ Y))) =
      if Disjoint J Y then (if J.card ≤ k then
        bit (Feasible (A ∪ B \ J) R (k-J.card) (X ∪ Y)) else 0) else 0 := by
    have hR' : R ⊆ ((A ∪ B) \ J).powersetCard 2 := by
      rw [hrem]; exact (mem_powerset.mp hR).trans (cross_sub _ _)
    rw [step_iff (show v ∉ A ∪ B by simp [hv,hvb]) (hj.trans subset_union_right)
      (hf F hF) hR',hrem,disjoint_union_right]
    have hd' := hdj.symm.mono_right hx
    by_cases h : Disjoint J Y <;> by_cases h' : J.card ≤ k <;> simp [bit,h,h',hd']
  rw [sum_congr rfl (fun F hF => sum_congr rfl (eq F hF))]
  by_cases h : Disjoint J Y <;> by_cases h' : J.card ≤ k <;>
    simp [h,h',card_powerset,cross_size hdj]
#print axioms bc_step

abbrev BT := ℕ → ℕ → ℕ → ℕ → ℕ → ℤ

def nonemptySum (T : BT) (a b k : ℕ) : ℤ :=
  ∑ x ∈ range (a+1), a.choose x •
    ∑ y ∈ range (b+1), b.choose y •
      (if x+y = 0 then 0 else (-1:ℤ)^(x+y) * T a b k x y)

def colourSum (T : BT) (a b k : ℕ) : ℤ :=
  T a b k 0 0 + nonemptySum T a b k

def bipEuler (A B : Labels) (k : ℕ) : ℤ :=
  ∑ G ∈ (cross A B).powerset, alt (A ∪ B) G k

lemma bip_sum (T : BT) (hd : Disjoint A B) (k : ℕ)
    (hseed : ∀ X ⊆ A, ∀ Y ⊆ B, X.card + Y.card ≠ 0 →
      bc A B k X Y = T A.card B.card k X.card Y.card) :
    bipEuler A B k = bc A B k ∅ ∅ + nonemptySum T A.card B.card k := by
  have expand : bipEuler A B k =
      ∑ X ∈ A.powerset, ∑ Y ∈ B.powerset, (-1:ℤ)^(X.card+Y.card) * bc A B k X Y := by
    unfold bipEuler alt bc
    simp_rw [split_sum _ _ hd,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun X hx => ?_
    rw [sum_comm]
    refine sum_congr rfl fun Y hy => ?_
    rw [card_union_of_disjoint (hd.mono (mem_powerset.mp hx) (mem_powerset.mp hy))]
  let f (x y : ℕ) : ℤ := if x+y = 0 then 0 else
    (-1:ℤ)^(x+y) * T A.card B.card k x y
  have step (X : Labels) (hx : X ∈ A.powerset) (Y : Labels) (hy : Y ∈ B.powerset) :
      (-1:ℤ)^(X.card+Y.card) * bc A B k X Y =
        (if X = ∅ then (if Y = ∅ then bc A B k ∅ ∅ else 0) else 0) + f X.card Y.card := by
    by_cases h : X.card+Y.card = 0
    · simp at h; simp [h.1,h.2,f]
    rw [hseed X (mem_powerset.mp hx) Y (mem_powerset.mp hy) h]
    unfold f; rw [if_neg h]
    by_cases hx' : X = ∅ <;> by_cases hy' : Y = ∅ <;> simp_all only
      [card_empty,zero_add,if_true,if_false,ne_eq,not_true_eq_false]
  rw [expand,sum_congr rfl (fun X hx => sum_congr rfl (step X hx))]
  simp_rw [sum_add_distrib]
  congr 1
  · simp
  · have hY (x : ℕ) := sum_powerset_apply_card (x := B) (f x)
    simp_rw [hY]
    exact sum_powerset_apply_card (x := A)
      (fun x => ∑ y ∈ range (B.card+1), B.card.choose y • f x y)

structure BipRules (T : BT) : Prop where
  step : ∀ a b k x y, x ≤ a → y ≤ b →
    T (a+1) b k (x+1) y =
      ∑ j ∈ range (b-y+1), (b-y).choose j •
        (if j ≤ k then (2:ℤ)^(a*j) * T a (b-j) (k-j) x y else 0)
  swap : ∀ a b k y, 0 < y → y ≤ b → T a b k 0 y = T b a k y 0
  base : ∀ a b k, min a b ≤ k → T a b k 0 0 = (2:ℤ)^(a*b)
  recover : ∀ a b k, k < min a b → T a b k 0 0 = -nonemptySum T a b k

theorem bip_correct {T : BT} (rules : BipRules T) (n : ℕ) :
    ∀ A B : Labels, A.card + B.card = n → Disjoint A B → ∀ k X Y, X ⊆ A → Y ⊆ B →
      bc A B k X Y = T A.card B.card k X.card Y.card := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have left (A B : Labels) (hn : A.card+B.card = n) (hd : Disjoint A B)
        (k : ℕ) (X Y : Labels) (hx : X ⊆ A) (hy : Y ⊆ B) (hne : X.Nonempty) :
        bc A B k X Y = T A.card B.card k X.card Y.card := by
      obtain ⟨v,hv⟩ := hne
      have hav := hx hv
      let W := A.erase v
      let Z := X.erase v
      have hz : Z ⊆ W := erase_subset_erase v hx
      have hw : W.card + 1 = A.card := card_erase_add_one hav
      have hx' : Z.card + 1 = X.card := card_erase_add_one hv
      have hd' : Disjoint (insert v W) B := by simpa [W,insert_erase hav]
      have step := bc_step hd' (by simp [W]) hz Y k
      rw [show insert v W = A from insert_erase hav,show insert v Z = X from insert_erase hv] at step
      rw [step,← hw,← hx',rules.step _ _ _ _ _ (card_le_card hz) (card_le_card hy)]
      let f (j : ℕ) := if j ≤ k then (2:ℤ)^(W.card*j) *
        T W.card (B.card-j) (k-j) Z.card Y.card else 0
      calc
        _ = ∑ J ∈ (B \ Y).powerset, f J.card := by
          refine sum_congr rfl fun J hJ => ?_
          rw [mem_powerset] at hJ
          have hsub : J ⊆ B := hJ.trans sdiff_subset
          have hz' := card_sdiff_of_subset hsub
          have hrec := ih (W.card + (B \ J).card) (by omega) W (B \ J) rfl
            (hd.mono (erase_subset _ _) sdiff_subset) (k-J.card) Z Y hz (by grind)
          rw [hrec,hz']
        _ = _ := by rw [sum_powerset_apply_card f,card_sdiff_of_subset hy]
    intro A B hn hd k
    have seed (X : Labels) (hx : X ⊆ A) (Y : Labels) (hy : Y ⊆ B)
        (hne : X.card + Y.card ≠ 0) :
        bc A B k X Y = T A.card B.card k X.card Y.card := by
      rcases X.eq_empty_or_nonempty with rfl|h
      · rw [card_empty] at hne ⊢
        rw [bc_comm,rules.swap _ _ _ _ (by omega) (card_le_card hy)]
        exact left B A (by omega) hd.symm k Y ∅ hy hx (card_pos.mp (by omega))
      exact left A B hn hd k X Y hx hy h
    intro X Y hx hy
    by_cases hne : X.card + Y.card = 0
    · simp at hne
      obtain ⟨rfl,rfl⟩ := hne
      rw [card_empty]
      by_cases hk : min A.card B.card ≤ k
      · rw [bc_all hd hk,rules.base _ _ _ hk]
      rw [rules.recover _ _ _ (by omega)]
      apply eq_neg_of_add_eq_zero_left
      rw [← bip_sum T hd k seed]
      refine sum_eq_zero fun G hG => cancellation
        ((mem_powerset.mp hG).trans (cross_sub A B)) ?_
      rw [card_union_of_disjoint hd]; omega
    exact seed X hx Y hy hne

theorem bipEuler_correct {T : BT} (rules : BipRules T) (hd : Disjoint A B) (k : ℕ) :
    bipEuler A B k = colourSum T A.card B.card k := by
  have h := bip_correct rules _ _ _ rfl hd k
  rw [bip_sum T hd k (fun X hx Y hy _ => h X Y hx hy),
    h ∅ ∅ (empty_subset _) (empty_subset _),card_empty]; rfl

#print axioms bip_correct
#print axioms bipEuler_correct
end VC.Wave
