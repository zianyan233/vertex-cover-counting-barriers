import Mathlib

/-!
Labeled graphs are subsets of the two-element subsets of a finite label set.
A forbidden label is one required to stay out of the cover.
-/
open Finset
open scoped Classical
namespace VC
abbrev Labels := Finset ℕ
abbrev Graph := Finset Labels

def Hits (D e : Labels) : Prop := ∃ x ∈ e, x ∈ D
def Feasible (V : Labels) (G : Graph) (k : ℕ) (X : Labels) : Prop :=
  ∃ D ⊆ V, D.card ≤ k ∧ Disjoint D X ∧ ∀ e ∈ G, Hits D e

noncomputable def bit (P : Prop) : ℤ := if P then 1 else 0
noncomputable def count (V : Labels) (k : ℕ) (X : Labels) : ℤ :=
  ∑ G ∈ (V.powersetCard 2).powerset, bit (Feasible V G k X)

variable {V C D E I X Y Z : Labels} {G : Graph} {k : ℕ}

-- On C select the union, on its complement the intersection.
def big (C D E : Labels) := (C ∩ (D ∪ E)) ∪ (D ∩ E)
def small (C D E : Labels) := ((D ∪ E) \ C) ∪ (D ∩ E)

lemma size_swap (C D E : Labels) :
    (big C D E).card + (small C D E).card = D.card + E.card := by
  have h₁ : big C D E ∪ small C D E = D ∪ E := by
    ext; simp [big, small]; tauto
  have h₂ : big C D E ∩ small C D E = D ∩ E := by
    ext; simp [big, small]; tauto
  rw [← card_union_add_card_inter, h₁, h₂, card_union_add_card_inter]

def Relax (V C Y : Labels) (G : Graph) (k : ℕ) (D : Labels) : Prop :=
  D ⊆ V ∧ D.card ≤ k ∧ Disjoint D Y ∧ ∀ e ∈ G, e ⊆ C ∨ Hits D e

lemma exchange {e : Labels} (he : e.card = 2) (hc : Hits C e)
    (hd : e ⊆ C ∨ Hits D e) (hf : Hits E e) :
    Hits (big C D E) e ∧ (e ⊆ C ∨ Hits (small C D E) e) := by
  obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp he
  simp [Hits, big, small] at *
  grind

lemma free_label (hG : G ⊆ V.powersetCard 2) (hc : ∀ e ∈ G, Hits C e)
    (hi : k < I.card) (hci : Disjoint C I) (hy : Y ⊆ C) :
    ∃ b ∈ I, ∀ Z : Labels, Z ⊆ I →
      (Feasible V G k (Y ∪ insert b Z) ↔ Feasible V G k (Y ∪ Z)) := by
  let S := V.powerset.filter (Relax V C Y G k)
  have memS : ∀ D, D ∈ S ↔ Relax V C Y G k D := by
    intro D; simp [S, Relax]
  by_cases h : S.Nonempty
  · obtain ⟨D,hd,hmin⟩ := exists_min_image S (fun D => (D ∩ C).card) h
    obtain ⟨hdv,hdk,hdy,hdg⟩ := (memS D).mp hd
    obtain ⟨b,hb,hbd⟩ := not_subset.mp (show ¬ I ⊆ D from fun hh =>
      (not_le.mpr hi) ((card_le_card hh).trans hdk))
    refine ⟨b,hb,fun Z hz => ⟨?_,?_⟩⟩
    · rintro ⟨E,he,hek,hed,heg⟩
      exact ⟨E,he,hek,hed.mono_right (by grind),heg⟩
    rintro ⟨E,he,hek,hed,heg⟩
    have hex := fun e h => exchange (mem_powersetCard.mp (hG h)).2 (hc e h) (hdg e h) (heg e h)
    have hbk : (big C D E).card ≤ k := by
      by_contra! hbad
      have hs : (small C D E).card ≤ k := by have := size_swap C D E; omega
      have hsm : small C D E ∈ S := by
        apply (memS _).mpr
        refine ⟨?_,hs,?_,fun e h => (hex e h).2⟩
        · unfold small; grind
        · rw [disjoint_left] at hdy hed ⊢
          unfold small; grind
      have heq : small C D E ∩ C = D ∩ C :=
        eq_of_subset_of_card_le (by unfold small; grind) (hmin _ hsm)
      have hsub : big C D E ⊆ E := by
        simp only [Finset.ext_iff, mem_inter, small, mem_union, mem_sdiff] at heq
        unfold big; grind
      exact hbad.not_ge ((card_le_card hsub).trans hek)
    refine ⟨big C D E, ?_, hbk, ?_, fun e h => (hex e h).1⟩
    · unfold big; grind
    · rw [disjoint_left] at hci hdy hed ⊢
      unfold big; grind
  · obtain ⟨b,hb⟩ := card_pos.mp (show 0 < I.card by omega)
    have no (Z : Labels) : ¬ Feasible V G k (Y ∪ Z) := by
      rintro ⟨D,hd,hdk,hdy,hdg⟩
      exact h ⟨D, (memS D).mpr ⟨hd,hdk,hdy.mono_right subset_union_left,
        fun e he => Or.inr (hdg e he)⟩⟩
    exact ⟨b,hb, fun Z _ => iff_of_false (no _) (no _)⟩

lemma split_sum {α : Type} [DecidableEq α] (C I : Finset α) (h : Disjoint C I) (f : Finset α → ℤ) :
    ∑ X ∈ (C ∪ I).powerset, f X =
    ∑ Y ∈ C.powerset, ∑ Z ∈ I.powerset, f (Y ∪ Z) := by
  rw [← sum_product' ]
  rw [disjoint_left] at h
  symm
  apply sum_bij' (fun p _ => p.1 ∪ p.2) (fun X _ => (X ∩ C, X ∩ I))
  · simp; grind
  · simp
  · simp [Finset.ext_iff]; grind
  · simp [Finset.ext_iff]; grind
  · intros; rfl

theorem cancellation (hG : G ⊆ V.powersetCard 2) (hn : 2*k < V.card) :
    ∑ X ∈ V.powerset, (-1 : ℤ)^X.card * bit (Feasible V G k X) = 0 := by
  by_cases h : Feasible V G k ∅
  · obtain ⟨C,hcv,hck,_,hc⟩ := h
    let I := V \ C
    have hi : k < I.card := by dsimp [I]; rw [card_sdiff_of_subset hcv]; omega
    have hci : Disjoint C I := disjoint_sdiff
    have eq : C ∪ I = V := union_sdiff_of_subset hcv
    conv_lhs => arg 1; rw [← eq]
    rw [split_sum C I hci]
    refine sum_eq_zero fun Y hy => ?_
    obtain ⟨b,hb,hfree⟩ := free_label hG hc hi hci (mem_powerset.mp hy)
    rw [← insert_erase hb, sum_powerset_insert (notMem_erase b I), ← sum_add_distrib]
    refine sum_eq_zero fun Z hz => ?_
    have hzi := mem_powerset.mp hz
    have hb' : b ∉ Y ∪ Z := by
      rw [mem_powerset] at hy
      rw [disjoint_left] at hci
      grind
    rw [hfree Z (hzi.trans (erase_subset _ _)), union_insert, card_insert_of_notMem hb',
      pow_succ]; ring
  · refine sum_eq_zero fun X _ => ?_
    have hx : ¬ Feasible V G k X := by
      rintro ⟨D,hd,hk,_,hg⟩
      exact h ⟨D,hd,hk,by simp,hg⟩
    simp [bit, hx]

#print axioms cancellation

def star (v : ℕ) (J : Labels) : Graph := J.image fun w => {v,w}

lemma edges_split (v : ℕ) (W : Labels) (hv : v ∉ W) :
    powersetCard 2 (insert v W) = star v W ∪ powersetCard 2 W ∧
    Disjoint (star v W) (powersetCard 2 W) := by
  constructor
  · ext e
    simp only [mem_union, star, mem_image, mem_powersetCard, card_eq_two]
    constructor
    · rintro ⟨hs,a,b,hab,rfl⟩
      have haa := hs (show a ∈ ({a,b} : Labels) by simp)
      have hbb := hs (show b ∈ ({a,b} : Labels) by simp)
      by_cases ha : a = v
      · subst a; exact Or.inl ⟨b,by grind,rfl⟩
      by_cases hb : b = v
      · subst b; exact Or.inl ⟨a,by grind,by ext; simp; tauto⟩
      exact Or.inr ⟨by grind,a,b,hab,rfl⟩
    · rintro (⟨w,hw,rfl⟩|⟨he,hc⟩)
      · exact ⟨by grind,v,w,by grind,rfl⟩
      · exact ⟨by grind,hc⟩
  · simp [disjoint_left, star]; grind

lemma star_sum (v : ℕ) (W : Labels) (hv : v ∉ W) (f : Graph → ℤ) :
    ∑ S ∈ (star v W).powerset, f S = ∑ J ∈ W.powerset, f (star v J) := by
  unfold star
  rw [powerset_image, sum_image]
  intro J hJ K hK he
  have hJW := mem_powerset.mp hJ
  have hKW := mem_powerset.mp hK
  ext x
  have h := Finset.ext_iff.mp he ({v,x} : Labels)
  simp only [mem_image] at h
  have aux : ∀ a, ({v,a} : Labels) = {v,x} → x ≠ v → a = x := by
    intro a ha hx
    have : x ∈ ({v,a} : Labels) := ha.symm ▸ (show x ∈ ({v,x} : Labels) by simp)
    grind
  constructor
  · intro hx
    obtain ⟨a,ha,hax⟩ := h.mp ⟨x,hx,rfl⟩
    exact (aux a hax (by grind)) ▸ ha
  · intro hx
    obtain ⟨a,ha,hax⟩ := h.mpr ⟨x,hx,rfl⟩
    exact (aux a hax (by grind)) ▸ ha

lemma step_iff {v : ℕ} {W J : Labels} {B R : Graph} (hv : v ∉ W) (hj : J ⊆ W)
    (hb : B ⊆ W.powersetCard 2 \ (W \ J).powersetCard 2)
    (hr : R ⊆ (W \ J).powersetCard 2) :
    Feasible (insert v W) (star v J ∪ (B ∪ R)) k (insert v X) ↔
      (Disjoint J X ∧ J.card ≤ k ∧ Feasible (W \ J) R (k-J.card) X) := by
  constructor
  · rintro ⟨D,hd,hk,hx,hg⟩
    rw [disjoint_left] at hx
    have hsub : J ⊆ D := by
      intro w hw
      have he := hg {v,w} (by simp [star]; exact Or.inl ⟨w, hw,rfl⟩)
      simp [Hits] at he; grind
    have := card_le_card hsub
    refine ⟨by rw [disjoint_left]; grind, by omega, D \ J, by grind, ?_,
      by rw [disjoint_left]; grind, ?_⟩
    · rw [card_sdiff_of_subset hsub]; omega
    · intro e he
      obtain ⟨x,hex,hxd⟩ := hg e (by grind)
      have := (mem_powersetCard.mp (hr he)).1 hex
      exact ⟨x,hex,by grind⟩
  · rintro ⟨hdis,hk,D,hd,hdc,hdx,hg⟩
    rw [disjoint_left] at hdis hdx
    refine ⟨J ∪ D,by grind,?_,by rw [disjoint_left]; grind,?_⟩
    · have := card_union_le J D; omega
    · intro e he
      rcases mem_union.mp he with hs | h
      · obtain ⟨w,hw,rfl⟩ := mem_image.mp hs
        exact ⟨w,by simp, by grind⟩
      rcases mem_union.mp h with he' | he'
      · have hbad := hb he'
        simp only [mem_sdiff, mem_powersetCard] at hbad
        unfold Hits; grind
      · obtain ⟨x,hxe,hxd⟩ := hg e he'
        exact ⟨x,hxe,by grind⟩

def free (w j : ℕ) : ℕ := 2 ^ (w.choose 2 - (w-j).choose 2)

theorem step_count {v : ℕ} {W : Labels} (hv : v ∉ W) (X : Labels) (k : ℕ) :
    count (insert v W) k (insert v X) =
    ∑ J ∈ (W \ X).powerset, if J.card ≤ k then
      (free W.card J.card : ℤ) * count (W \ J) (k-J.card) X else 0 := by
  have hx : (W \ X).powerset = W.powerset.filter (fun J => Disjoint J X) := by
    ext; simp [disjoint_left]; grind
  obtain ⟨hs,hd⟩ := edges_split v W hv
  unfold count
  rw [hs,split_sum _ _ hd,star_sum _ _ hv,hx,sum_filter]
  refine sum_congr rfl fun J hj => ?_
  rw [mem_powerset] at hj
  have sub := powersetCard_mono (n := 2) (sdiff_subset (s := W) (t := J))
  let L := W.powersetCard 2 \ (W \ J).powersetCard 2
  have hu : L ∪ (W \ J).powersetCard 2 = W.powersetCard 2 := sdiff_union_of_subset sub
  have hdis : Disjoint L ((W \ J).powersetCard 2) := disjoint_sdiff.symm
  conv_lhs => arg 1; rw [← hu]
  rw [split_sum _ _ hdis]
  have eq : ∀ B ∈ L.powerset, ∀ R ∈ ((W \ J).powersetCard 2).powerset,
      bit (Feasible (insert v W) (star v J ∪ (B ∪ R)) k (insert v X)) =
      if Disjoint J X then (if J.card ≤ k then bit (Feasible (W \ J) R (k-J.card) X)
        else 0) else 0 := by
    intro B hb R hr
    rw [step_iff hv hj (mem_powerset.mp hb) (mem_powerset.mp hr)]
    by_cases hdj : Disjoint J X <;> by_cases hjk : J.card ≤ k <;> simp [bit,hdj,hjk]
  rw [sum_congr rfl (fun B hb => sum_congr rfl (eq B hb))]
  have hL : L.powerset.card = free W.card J.card := by
    unfold L free
    rw [card_powerset,card_sdiff_of_subset sub,card_powersetCard,card_powersetCard,
      card_sdiff_of_subset hj]
  by_cases hdj : Disjoint J X <;> by_cases hjk : J.card ≤ k <;> simp only [hdj,hjk,if_true,if_false,sum_const,hL,nsmul_eq_mul,mul_zero]
#print axioms step_count

lemma rename {W : Labels} (h : V.card = W.card) (k : ℕ) : count V k ∅ = count W k ∅ := by
  let e : V ≃ W := Fintype.equivOfCardEq (by simpa using h)
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair (fun x : V => (x : ℕ))
    (fun x : V => (e x : ℕ)) Subtype.val_injective (Subtype.val_injective.comp e.injective)
  have hvp : V.image p = W := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      rw [hp ⟨x,hx⟩]; exact (e ⟨x,hx⟩).property
    · rw [card_image_of_injective _ p.injective, h]
  subst W
  have im (q : Equiv.Perm ℕ) (S : Labels) (G : Graph) :
      Feasible S G k ∅ → Feasible (S.image q) (G.image (fun e => e.image q)) k ∅ := by
    rintro ⟨D,hd,hk,_,hg⟩
    refine ⟨D.image q, image_mono q hd, card_image_le.trans hk, by simp, ?_⟩
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    obtain ⟨x,hx,hxd⟩ := hg b hb
    exact ⟨q x,mem_image_of_mem _ hx,mem_image_of_mem _ hxd⟩
  have hcard (q : Equiv.Perm ℕ) (S : Labels) (G : Graph) (hg : G ∈ (S.powersetCard 2).powerset) :
      G.image (fun e => e.image q) ∈ ((S.image q).powersetCard 2).powerset := by
    rw [mem_powerset] at hg ⊢
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    obtain ⟨hs,hb⟩ := mem_powersetCard.mp (hg hb)
    exact mem_powersetCard.mpr ⟨image_mono q hs,by rw [card_image_of_injective _ q.injective,hb]⟩
  unfold count
  refine sum_bij' (fun G _ => G.image (fun a => a.image p))
    (fun G _ => G.image (fun a => a.image p.symm)) ?_ ?_ ?_ ?_ ?_
  · exact hcard p V
  · intro G hg; simpa [image_image,Function.comp_def] using hcard p.symm _ G hg
  · intros; simp [image_image,Function.comp_def]
  · intros; simp [image_image,Function.comp_def]
  · intro G _
    congr 1
    apply propext
    exact ⟨im p _ _,fun h => by simpa [image_image,Function.comp_def] using im p.symm _ _ h⟩

-- The numerical recurrence. Nonzero seed sizes only refer to smaller graphs.
def advance (T : ℕ → ℕ → ℕ → ℤ) (w k x : ℕ) :=
  ∑ j ∈ range (w-x+1), (w-x).choose j •
    (if j ≤ k then (free w j : ℤ) * T (w-j) (k-j) x else 0)

def recover (T : ℕ → ℕ → ℕ → ℤ) (n k : ℕ) :=
  -(∑ x ∈ (range (n+1)).erase 0, n.choose x • ((-1 : ℤ)^x * T n k x))

theorem table_correct (T : ℕ → ℕ → ℕ → ℤ)
    (base : ∀ n k, n ≤ 2*k → T n k 0 = count (range n) k ∅)
    (pos : ∀ w k x, x ≤ w → T (w+1) k (x+1) = advance T w k x)
    (zero : ∀ n k, 2*k < n → T n k 0 = recover T n k)
    (n : ℕ) : ∀ V : Labels, V.card = n → ∀ k X, X ⊆ V → count V k X = T n k X.card := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V hn k
    have seed (X : Labels) (hs : X ⊆ V) (hne : X.Nonempty) : count V k X = T n k X.card := by
      obtain ⟨v,hv⟩ := hne
      have h' := hs hv
      let W := V.erase v
      let Y := X.erase v
      have hy : Y ⊆ W := erase_subset_erase v hs
      have eqn : n = W.card+1 := by simp [W,card_erase_of_mem h']; have := card_pos.mpr ⟨v,h'⟩; omega
      have eqx : X.card = Y.card+1 := by simp [Y,card_erase_of_mem hv]; have := card_pos.mpr (show X.Nonempty from ⟨v,hv⟩); omega
      have ins : insert v W = V := insert_erase h'
      have ins' : insert v Y = X := insert_erase hv
      have hh := step_count (show v ∉ W by simp [W]) Y k
      rw [ins, ins'] at hh
      rw [hh,eqn,eqx,pos _ _ _ (card_le_card hy)]
      let f := fun j : ℕ => if j ≤ k then (free W.card j : ℤ) * T (W.card-j) (k-j) Y.card else 0
      calc
        _ = ∑ J ∈ (W \ Y).powerset, f J.card := by
          refine sum_congr rfl fun J hj => ?_
          rw [mem_powerset] at hj
          have sub : J ⊆ W := by grind
          have hi := ih (W.card-J.card) (by omega) (W \ J) (card_sdiff_of_subset sub)
            (k-J.card) Y (by grind)
          rw [hi]
        _ = _ := by rw [sum_powerset_apply_card f,card_sdiff_of_subset hy]; rfl
    intro X hs
    rcases X.eq_empty_or_nonempty with rfl|hne
    · rw [card_empty]
      by_cases hk : n ≤ 2*k
      · rw [base n k hk]; exact rename (by simp [hn]) k
      have hc : ∑ X ∈ V.powerset, (-1 : ℤ)^X.card * count V k X = 0 := by
        unfold count
        simp_rw [mul_sum]
        rw [sum_comm]
        exact sum_eq_zero fun G hg => cancellation (mem_powerset.mp hg) (by omega)
      rw [← add_sum_erase _ _ (mem_powerset.mpr (empty_subset V)),card_empty,pow_zero,one_mul] at hc
      rw [zero n k (by omega), recover, eq_neg_of_add_eq_zero_left hc]
      let f := fun j : ℕ => (-1 : ℤ)^j * T n k j
      have hid := sum_powerset_apply_card (x := V) f
      rw [hn,← add_sum_erase _ _ (mem_powerset.mpr (empty_subset V)),
        ← add_sum_erase (range (n+1)) _ (show 0 ∈ range (n+1) by simp),
        card_empty,Nat.choose_zero_right,one_smul] at hid
      rw [← add_left_cancel hid]
      congr 1
      refine sum_congr rfl fun X hx => ?_
      obtain ⟨hne,hx⟩ := mem_erase.mp hx
      rw [seed _ (mem_powerset.mp hx) (nonempty_iff_ne_empty.mpr hne)]
    · exact seed X hs hne

#print axioms table_correct
end VC
-- Appendix to Counting.lean.
namespace VC
open Finset
open scoped Classical
variable {V A B X : Labels} {k : ℕ}

-- All pairs are edges except those inside one of the two designated blocks.
def blocks (V A B : Labels) := (V.powersetCard 2).filter (fun e => ¬ e ⊆ A ∧ ¬ e ⊆ B)

lemma one_block {R : Labels}
    (hd : Disjoint A B) (h : 2 ≤ R.card)
    (hh : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → ({a,b} : Labels) ⊆ A ∨ ({a,b} : Labels) ⊆ B) :
    R ⊆ A ∨ R ⊆ B := by
  obtain ⟨a,ha',b,hb',hne⟩ := one_lt_card.mp h
  have aux (x) (hx : x ∈ R) (he : a ≠ x) := hh a ha' x hx he
  rw [disjoint_left] at hd
  have he := aux b hb' hne
  simp only [insert_subset_iff,singleton_subset_iff] at he aux
  grind

lemma blocks_test (hx : X ⊆ V) (ha : A ⊆ V) (hb : B ⊆ V) (hd : Disjoint A B)
    (hk : k+2 ≤ V.card) (hca : A.card ≤ V.card-k) (hcb : B.card ≤ V.card-k) :
    Feasible V (blocks V A B) k X ↔
    (X ⊆ A ∧ A.card = V.card-k ∨ X ⊆ B ∧ B.card = V.card-k) := by
  constructor
  · rintro ⟨D,hdv,hdk,hdx,hg⟩
    rw [disjoint_left] at hdx
    have hcard := card_sdiff_of_subset hdv
    have pair : ∀ a ∈ V \ D, ∀ b ∈ V \ D, a ≠ b →
        ({a,b} : Labels) ⊆ A ∨ ({a,b} : Labels) ⊆ B := by
      intro a ha' b hb' hne
      by_contra! h
      have := hg {a,b} (mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨insert_subset_iff.mpr ⟨(mem_sdiff.mp ha').1,singleton_subset_iff.mpr
          (mem_sdiff.mp hb').1⟩,card_eq_two.mpr ⟨a,b,hne,rfl⟩⟩,h⟩)
      simp [Hits] at this; grind
    rcases one_block hd (show 2 ≤ (V \ D).card by omega) pair with h|h
    · have := card_le_card h; exact Or.inl ⟨by grind,by omega⟩
    · have := card_le_card h; exact Or.inr ⟨by grind,by omega⟩
  · rintro (⟨h,he⟩|⟨h,he⟩)
    · refine ⟨V \ A,sdiff_subset,by rw [card_sdiff_of_subset ha]; omega,
        by rw [disjoint_left]; grind,?_⟩
      intro e he
      simp only [blocks,mem_filter,mem_powersetCard] at he
      unfold Hits; grind
    · refine ⟨V \ B,sdiff_subset,by rw [card_sdiff_of_subset hb]; omega,
        by rw [disjoint_left]; grind,?_⟩
      intro e he
      simp only [blocks,mem_filter,mem_powersetCard] at he
      unfold Hits; grind

theorem no_linear_recovery (hk : k+2 ≤ V.card) (hn : V.card ≤ 2*k)
    (c : Labels → ℚ) (d : ℚ)
    (h : ∀ G ⊆ V.powersetCard 2, (bit (Feasible V G k ∅) : ℚ) =
      d + ∑ X ∈ V.powerset.erase ∅, c X * bit (Feasible V G k X)) : False := by
  obtain ⟨A,ha,hca⟩ := exists_subset_card_eq (s := V) (n := V.card-k) (by omega)
  obtain ⟨B,hb,hcb⟩ := exists_subset_card_eq (s := V \ A) (n := V.card-k)
    (by rw [card_sdiff_of_subset ha]; omega)
  have hv : B ⊆ V := hb.trans sdiff_subset
  have hd : Disjoint A B := disjoint_sdiff.mono_right hb
  let val := fun P Q X => (bit (Feasible V (blocks V P Q) k X) : ℚ)
  have e (P Q) : val P Q ∅ = d + ∑ X ∈ V.powerset.erase ∅, c X * val P Q X :=
    h _ (filter_subset _ _)
  have main (X) (hx : X ⊆ V) :
      val A B X - val A ∅ X - val ∅ B X + val ∅ ∅ X = if X = ∅ then -1 else 0 := by
    have he : (∅ : Labels).card < V.card-k := by simp; omega
    have both : X ⊆ A → X ⊆ B → X = ∅ := by
      rw [disjoint_left] at hd; intro h₁ h₂; ext; grind
    simp only [val,bit,blocks_test hx ha hv hd hk hca.le hcb.le,
      blocks_test hx ha (empty_subset _) (by simp) hk hca.le he.le,
      blocks_test hx (empty_subset _) hv (by simp) hk he.le hcb.le,
      blocks_test hx (empty_subset _) (empty_subset _) (by simp) hk he.le he.le,hca,hcb,
      he.ne, and_true, and_false, or_false, false_or]
    by_cases hxe : X = ∅
    · simp [hxe]
    by_cases hxA : X ⊆ A
    · have hxB : ¬X ⊆ B := fun hh => hxe (both hxA hh)
      simp [hxe,hxA,hxB]
    · simp [hxe,hxA]
  have hh := main ∅ (empty_subset _)
  rw [e,e,e,e,if_pos rfl] at hh
  have hzero : ∑ X ∈ V.powerset.erase ∅,
      (c X * val A B X - c X * val A ∅ X - c X * val ∅ B X + c X * val ∅ ∅ X) = 0 := by
    refine sum_eq_zero fun X hx => ?_
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    rw [← mul_sub,← mul_sub,← mul_add,main X (mem_powerset.mp hx),if_neg hne,mul_zero]
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib] at hzero
  linarith
#print axioms no_linear_recovery
end VC

namespace VC
open Finset
open scoped Classical
variable {V X : Labels} {k : ℕ}

lemma all_graphs (hk : V.card ≤ k+1) : count V k ∅ = (2:ℤ)^(V.card.choose 2) := by
  have h (G) (hg : G ∈ (V.powersetCard 2).powerset) : Feasible V G k ∅ := by
    rcases V.eq_empty_or_nonempty with rfl|hne
    · simp [Feasible] at *
      intro e he
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp (hg he)
      have := card_le_card hs
      simp [hc] at this
    obtain ⟨v,hv⟩ := hne
    refine ⟨V.erase v,erase_subset _ _,by rw [card_erase_of_mem hv]; omega,by simp,?_⟩
    intro e he
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp (mem_powerset.mp hg he)
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < e.card by omega)
    unfold Hits; grind
  unfold count
  calc
    _ = ∑ _ ∈ (V.powersetCard 2).powerset, (1:ℤ) := sum_congr rfl
      (fun G hg => by simp [bit,h G hg])
    _ = _ := by simp

lemma all_but_one (hk : V.card = k+2) : count V k ∅ = (2:ℤ)^(V.card.choose 2)-1 := by
  let L := V.powersetCard 2
  have h (G) (hg : G ∈ L.powerset) : Feasible V G k ∅ ↔ L ≠ G := by
    constructor
    · rintro ⟨D,hd,hk',_,hc⟩ rfl
      have hs := card_sdiff_of_subset hd
      obtain ⟨e,he,hec⟩ := exists_subset_card_eq (show 2 ≤ (V \ D).card by omega)
      have hmem : e ∈ V.powersetCard 2 := mem_powersetCard.mpr ⟨he.trans sdiff_subset,hec⟩
      obtain ⟨x,hx,hxd⟩ := hc e hmem
      exact (mem_sdiff.mp (he hx)).2 hxd
    · intro hne
      obtain ⟨e,he,hen⟩ := not_subset.mp (show ¬ L ⊆ G from fun h =>
        hne (Subset.antisymm h (mem_powerset.mp hg)))
      obtain ⟨hes,hec⟩ := mem_powersetCard.mp he
      refine ⟨V \ e,sdiff_subset, by rw [card_sdiff_of_subset hes]; omega,by simp,?_⟩
      intro f hf
      obtain ⟨hfs,hfc⟩ := mem_powersetCard.mp (mem_powerset.mp hg hf)
      have hns : ¬f ⊆ e := fun h => hen ((eq_of_subset_of_card_le h (by omega)) ▸ hf)
      obtain ⟨x,hx,hxe⟩ := not_subset.mp hns
      exact ⟨x,hx,mem_sdiff.mpr ⟨hfs hx,hxe⟩⟩
  change (∑ G ∈ L.powerset, bit (Feasible V G k ∅)) = _
  calc
    _ = ∑ G ∈ L.powerset, ((1:ℤ) - if L = G then 1 else 0) := by
      refine sum_congr rfl fun G hg => ?_
      rw [h G hg]; by_cases he : L = G <;> simp [bit,he]
    _ = _ := by rw [sum_sub_distrib]; simp [L]

lemma vanishes (j : ℕ) (hj : j < V.card) (b : ℤ) :
    ∑ X ∈ V.powerset, (-1:ℤ)^X.card * ((V.card-X.card).choose j * b) = 0 := by
  have eq (X : Labels) (hx : X ∈ V.powerset) :
      (V.card-X.card).choose j = ((V.powersetCard j).filter (fun Y => X ⊆ V \ Y)).card := by
    rw [← card_sdiff_of_subset (mem_powerset.mp hx), ← card_powersetCard]
    congr 1
    ext; simp; grind
  calc
    _ = ∑ X ∈ V.powerset, ∑ Y ∈ V.powersetCard j,
        if X ⊆ V \ Y then (-1:ℤ)^X.card * b else 0 := by
      refine sum_congr rfl fun X hx => ?_
      rw [← sum_filter, sum_const, eq X hx, nsmul_eq_mul]; ring
    _ = _ := by
      rw [sum_comm]
      refine sum_eq_zero fun Y hy => ?_
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hy
      have hnon : (V \ Y).Nonempty := by rw [←card_pos,card_sdiff_of_subset hs]; omega
      have hf : V.powerset.filter (fun X => X ⊆ V \ Y) = (V \ Y).powerset := by
        ext; simp; grind
      rw [← sum_filter, hf, ← sum_mul, sum_powerset_neg_one_pow_card_of_nonempty hnon,zero_mul]

def a (n : ℕ) : ℤ := 2^(n-1)
def b (n : ℕ) : ℤ := 2^(2*n-3)
def model (n k u : ℕ) : ℤ :=
  if k = 0 then 1 else if k = 1 then
    1 + u * (a n - 1) - (u.choose 2 : ℤ)
  else 1 + u * (a n - 1) + (u.choose 2 : ℤ) * (b n - 2*a n + 1) +
    (u.choose 3 : ℤ) * (7-3*a n)

lemma model_vanishes (hk : k ≤ 2) (h : 2*k < V.card) :
    ∑ X ∈ V.powerset, (-1:ℤ)^X.card * model V.card k (V.card-X.card) = 0 := by
  have z := vanishes (V := V) 0 (by omega) 1
  simp only [Nat.choose_zero_right,Nat.cast_one,mul_one] at z
  rcases k with _|_|k
  · simpa [model] using z
  all_goals
    have o := vanishes (V := V) 1 (by omega) (a V.card - 1)
    simp only [Nat.choose_one_right] at o
  · have t := vanishes (V := V) 2 (by omega) 1
    simp only [mul_one] at t
    simp only [model,show 1 ≠ (0:ℕ) by decide, if_false,if_true,mul_sub,mul_add,
      sum_sub_distrib,sum_add_distrib,mul_one] at *
    rw [z,o,t]; ring
  · have ht := vanishes (V := V) 2 (by omega) (b V.card-2*a V.card+1)
    have hu := vanishes (V := V) 3 (by omega) (7-3*a V.card)
    have : k = 0 := by omega
    subst k
    simp only [model,show 2 ≠ (0:ℕ) by decide,show 2 ≠ (1:ℕ) by decide,
      if_false,mul_add,sum_add_distrib,mul_one] at *
    rw [z,o,ht,hu]; ring

lemma dec_choose (u j : ℕ) :
    (u:ℤ) * ((u-1).choose j : ℤ) = (u.choose (j+1) : ℤ) * (j+1:ℕ) := by
  cases u with
  | zero => simp
  | succ u =>
    have h := Nat.add_one_mul_choose_eq u j
    norm_cast

lemma advance_model (w k u : ℕ) (hu : u ≤ w) (hk : k ≤ 2) :
    (∑ j ∈ range (u+1), u.choose j •
      (if j ≤ k then (free w j : ℤ) * model (w-j) (k-j) (u-j) else 0)) =
      model (w+1) k u := by
  let f (j : ℕ) : ℤ := u.choose j •
      (if j ≤ k then (free w j : ℤ) * model (w-j) (k-j) (u-j) else 0)
  have eq : (∑ j ∈ range (u+1), f j) = ∑ j ∈ range (k+1), f j := by
    rcases le_total u k with h|h
    · refine sum_subset (range_mono (by omega)) ?_
      intro i hi hn
      have hi' : u < i := by simp at hn; omega
      simp [f,Nat.choose_eq_zero_of_lt hi']
    · symm; refine sum_subset (range_mono (by omega)) ?_
      intro i hi hn
      have hi' : ¬i ≤ k := by simp at hn; omega
      simp [f,hi']
  change ∑ j ∈ range (u+1), f j = _
  rw [eq]
  dsimp only [f]
  by_cases hw : w < 2
  · interval_cases w <;> interval_cases k <;> interval_cases u <;> decide
  obtain ⟨r,rfl⟩ : ∃ r, w = r+2 := ⟨w-2,by omega⟩
  have f0 : (free (r+2) 0 : ℤ) = 1 := by simp [free]
  have f1 : (free (r+2) 1 : ℤ) = a (r+2) := by
    simp [free,a,Nat.choose_succ_succ' (r+1) 1]
  have f2 : (free (r+2) 2 : ℤ) = b (r+2) := by
    have h : (r+2).choose 2 - r.choose 2 = 2*(r+2)-3 := by
      rw [Nat.choose_succ_succ' (r+1) 1,Nat.choose_succ_succ' r 1,
        Nat.choose_one_right,Nat.choose_one_right]; norm_num; omega
    simp [free,b,h]
  have d₁ : a (r+2+1) = 2*a (r+2) := by simp [a,pow_succ]; ring
  have d₂ : b (r+2+1) = 4*b (r+2) := by
    unfold b; rw [show 2*(r+2+1)-3 = 2*(r+2)-3+2 by omega, pow_add]; ring
  have d₃ : b (r+2) = a (r+2) * a (r+1) := by
    unfold a b; rw [← pow_add]; congr 1; omega
  have e₁ := dec_choose u 1
  have e₂ := dec_choose u 2
  norm_num at e₁ e₂
  interval_cases k <;>
    norm_num [sum_range_succ,model,nsmul_eq_mul,f0,f1,f2,d₁,d₂,d₃]
  · ring
  · linear_combination
      (a (r+2) * (a (r+1) - 1)) * e₁ - a (r+2) * e₂

theorem closed (n : ℕ) : ∀ (V : Labels), V.card = n → ∀ k, k ≤ 2 →
    ∀ X ⊆ V, count V k X = model n k (n-X.card) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V hn k hk
    have step (X : Labels) (hs : X ⊆ V) (hne : X.Nonempty) :
        count V k X = model n k (n-X.card) := by
      obtain ⟨v,hv⟩ := hne
      have h' := hs hv
      let W := V.erase v
      let Y := X.erase v
      have hy : Y ⊆ W := erase_subset_erase v hs
      have eqn : n = W.card+1 := by simp [W,card_erase_of_mem h']; have := card_pos.mpr ⟨v,h'⟩; omega
      have eqx : X.card = Y.card+1 := by simp [Y,card_erase_of_mem hv]; have : 0 < X.card := card_pos.mpr ⟨v,hv⟩; omega
      have ins : insert v W = V := insert_erase h'
      have ins' : insert v Y = X := insert_erase hv
      have hh := step_count (show v ∉ W by simp [W]) Y k
      rw [ins,ins'] at hh
      rw [hh,eqn,eqx,Nat.add_sub_add_right]
      let f := fun j : ℕ => if j ≤ k then (free W.card j : ℤ) *
          model (W.card-j) (k-j) (W.card-Y.card-j) else 0
      calc
        _ = ∑ J ∈ (W \ Y).powerset, f J.card := by
          refine sum_congr rfl fun J hj => ?_
          rw [mem_powerset] at hj
          have sub : J ⊆ W := by grind
          have hi := ih (W.card-J.card) (by omega) (W \ J) (card_sdiff_of_subset sub)
            (k-J.card) (by omega) Y (by grind)
          rw [hi, show W.card-J.card-Y.card = W.card-Y.card-J.card by omega]
        _ = _ := by
          rw [sum_powerset_apply_card f,card_sdiff_of_subset hy]
          exact advance_model _ _ _ (Nat.sub_le _ _) hk
    intro X hx
    rcases X.eq_empty_or_nonempty with rfl|hne
    · by_cases hbig : 2*k < n
      · have hc : ∑ X ∈ V.powerset, (-1 : ℤ)^X.card * count V k X = 0 := by
          unfold count; simp_rw [mul_sum]; rw [sum_comm]
          exact sum_eq_zero fun G hg => cancellation (mem_powerset.mp hg) (by omega)
        have hm := model_vanishes (V := V) hk (by omega)
        rw [hn] at hm
        rw [← add_sum_erase _ _ (mem_powerset.mpr (empty_subset V)),card_empty,pow_zero,one_mul] at hc hm
        rw [card_empty]
        have he : ∑ X ∈ V.powerset.erase ∅, (-1:ℤ)^X.card * count V k X =
            ∑ X ∈ V.powerset.erase ∅, (-1:ℤ)^X.card * model n k (n-X.card) := by
          refine sum_congr rfl fun X hX => ?_
          obtain ⟨h₁,h₂⟩ := mem_erase.mp hX
          rw [step _ (mem_powerset.mp h₂) (nonempty_iff_ne_empty.mpr h₁)]
        rw [he] at hc
        exact add_right_cancel (hc.trans hm.symm)
      · by_cases h : V.card ≤ k+1
        · rw [all_graphs h,hn,card_empty]
          have hnle : n ≤ k+1 := by omega
          interval_cases k <;> interval_cases n <;> decide
        · rw [all_but_one (by omega),hn,card_empty]
          have hk2 : k = 2 := by omega
          have hn4 : n = 4 := by omega
          rw [hn4,hk2]; decide
    · exact step X hx hne

#print axioms closed
#print axioms all_graphs
#print axioms all_but_one
end VC

namespace VC
open Finset
open scoped Classical

-- Concrete recursion, using the mathematical count on the small bases.
noncomputable def table (n k x : ℕ) : ℤ :=
  if x = 0 then
    if n ≤ 2*k then count (range n) k ∅
    else -(∑ y ∈ (range (n+1)).erase 0, if y = 0 then 0 else n.choose y • ((-1 : ℤ)^y * table n k y))
  else
    if n = 0 then 0 else ∑ j ∈ range (n-x+1), (n-x).choose j •
      (if j ≤ k then (free (n-1) j : ℤ) * table (n-1-j) (k-j) (x-1) else 0)
termination_by (n, if x = 0 then 1 else 0)
decreasing_by
  · simp_all; exact Prod.Lex.right _ (by decide)
  · have : n ≠ 0 := by assumption
    decreasing_tactic

theorem algorithm_correct (n : ℕ) (V : Labels) (hn : V.card = n) (k : ℕ) (X : Labels)
    (hx : X ⊆ V) : count V k X = table n k X.card := by
  apply table_correct table _ _ _ n V hn k X hx
  · intro m b h; rw [table,if_pos rfl,if_pos h]
  · intro w b t _; rw [table, if_neg (Nat.succ_ne_zero t)]
    simp [advance]
  · intro m b h; rw [table, if_pos rfl, if_neg (not_le.mpr h)]
    unfold recover; congr 1
    exact sum_congr rfl fun _ hy => if_neg (mem_erase.mp hy).1

theorem cap (V X : Labels) (k : ℕ) : count V (min k V.card) X = count V k X := by
  unfold count
  apply sum_congr rfl
  intro G _
  congr 1
  apply propext
  constructor
  · rintro ⟨D,hd,hk,hx,hg⟩; exact ⟨D,hd,le_trans hk (min_le_left _ _),hx,hg⟩
  · rintro ⟨D,hd,hk,hx,hg⟩; exact ⟨D,hd,le_min hk (card_le_card hd),hx,hg⟩

#print axioms cap
#print axioms algorithm_correct
end VC

namespace VC
open Finset
open scoped Classical
theorem base_mask (V : Labels) (G : Graph) (k : ℕ) (h : k ≤ V.card) :
    Feasible V G k ∅ ↔
    ((V.powersetCard k).filter (fun D => ∀ e ∈ G, Hits D e)).Nonempty := by
  constructor
  · rintro ⟨D,hd,hk,_,hg⟩
    obtain ⟨E,de,ev,he⟩ := exists_subsuperset_card_eq hd hk h
    refine ⟨E,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨ev,he⟩,?_⟩⟩
    intro e h
    obtain ⟨x,hx,hxd⟩ := hg e h
    exact ⟨x,hx,de hxd⟩
  · rintro ⟨D,hd⟩
    obtain ⟨hs,hg⟩ := mem_filter.mp hd
    obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp hs
    exact ⟨D,h₁,h₂.le,by simp,hg⟩

theorem base_sizes (V : Labels) (n k m : ℕ) (hn : V.card ≤ n) (hk : V.card ≤ 2*k) :
    (V.powersetCard 2).powerset.card * (V.powersetCard m).card ≤
      2^((min n (2*k)).choose 2 + min n (2*k)) := by
  rw [card_powerset,card_powersetCard,pow_add]
  have le := le_min hn hk
  apply Nat.mul_le_mul
  · exact Nat.pow_le_pow_right (by decide) (Nat.choose_le_choose _ le)
  · apply le_trans (b := V.powerset.card)
    · exact card_le_card fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1
    rw [card_powerset]; exact Nat.pow_le_pow_right (by decide) le
#print axioms base_mask
#print axioms base_sizes
end VC

namespace VC
open Finset
open scoped Classical

-- The complement count tests the presence of a complete subgraph
-- on at least n-k vertices. This includes k=n and the empty witness.
theorem complement (V : Labels) (G : Graph) (h : G ⊆ V.powersetCard 2) (k : ℕ) :
    Feasible V G k ∅ ↔ ∃ S ⊆ V, V.card-k ≤ S.card ∧
      S.powersetCard 2 ⊆ (V.powersetCard 2 \ G) := by
  constructor
  · rintro ⟨D,hd,hk,_,hc⟩
    refine ⟨V \ D,sdiff_subset,by rw [card_sdiff_of_subset hd]; omega,?_⟩
    intro e he
    refine mem_sdiff.mpr ⟨powersetCard_mono sdiff_subset he,?_⟩
    intro hg
    obtain ⟨x,hx,hxd⟩ := hc e hg
    exact (mem_sdiff.mp ((mem_powersetCard.mp he).1 hx)).2 hxd
  · rintro ⟨S,hs,hk,hc⟩
    refine ⟨V \ S,sdiff_subset,by rw [card_sdiff_of_subset hs]; omega,by simp,?_⟩
    intro e he
    obtain ⟨hv,h2⟩ := mem_powersetCard.mp (h he)
    have hn : ¬ e ⊆ S := fun hh => (mem_sdiff.mp (hc (mem_powersetCard.mpr ⟨hh,h2⟩))).2 he
    obtain ⟨x,hx,hnx⟩ := not_subset.mp hn
    exact ⟨x,hx,mem_sdiff.mpr ⟨hv hx,hnx⟩⟩

#print axioms complement
end VC
