import Counting

/-!
The signed error in the cover recurrence at exactly twice the budget.
It is supported on graphs with a balanced proper two-colouring and no
smaller cover. Splitting disconnected graphs removes colouring multiplicity.
-/
open Finset
open scoped Classical
noncomputable section
namespace VC.Wave
variable {V C I Y U W : Labels} {G H : Graph} {k : ℕ}

def alt (V : Labels) (G : Graph) (k : ℕ) : ℤ :=
  ∑ X ∈ V.powerset, (-1 : ℤ)^X.card * bit (Feasible V G k X)

def CV (G : Graph) (C : Labels) : Prop := ∀ e ∈ G, Hits C e

def Proper (V : Labels) (G : Graph) (C : Labels) : Prop :=
  CV G C ∧ CV G (V \ C)

def Large (V : Labels) (G : Graph) : Prop :=
  ∀ D ⊆ V, CV G D → V.card ≤ 2 * D.card

-- A minimizer of *total* size for the crossing edges suffices. When
-- |I|=k we break ties by requiring it to miss a point of I.
lemma free_diag (hG : G ⊆ V.powersetCard 2) (hc : CV G C)
    (hpos : 0 < I.card) (hi : k ≤ I.card) (hci : Disjoint C I) (hy : Y ⊆ C)
    (hbad : I.card = k → ¬ CV G I) :
    ∃ b ∈ I, ∀ Z : Labels, Z ⊆ I →
      (Feasible V G k (Y ∪ insert b Z) ↔ Feasible V G k (Y ∪ Z)) := by
  have miss (E : Labels) (hek : E.card ≤ k) (heg : CV G E) : ¬ I ⊆ E := by
    intro h
    have := card_le_card h
    have heq := eq_of_subset_of_card_le h (by omega)
    exact hbad (by omega) (heq.symm ▸ heg)
  let S := V.powerset.filter fun D => Relax V C Y G k D ∧ ¬ I ⊆ D
  by_cases h : Feasible V G k Y
  · obtain ⟨E,he,hek,hey,heg⟩ := h
    have hne : S.Nonempty := ⟨E,mem_filter.mpr ⟨mem_powerset.mpr he,
      ⟨he,hek,hey,fun e hx => Or.inr (heg e hx)⟩,miss E hek heg⟩⟩
    obtain ⟨D,hd,hmin⟩ := exists_min_image S Finset.card hne
    obtain ⟨_,⟨hdv,hdk,hdy,hdg⟩,hdi⟩ := mem_filter.mp hd
    obtain ⟨b,hb,hbd⟩ := not_subset.mp hdi
    refine ⟨b,hb,fun Z _ => ⟨?_,?_⟩⟩
    · rintro ⟨F,hf,hfk,hfd,hfg⟩
      exact ⟨F,hf,hfk,hfd.mono_right (by grind),hfg⟩
    rintro ⟨F,hf,hfk,hfd,hfg⟩
    have hex := fun e h => exchange (mem_powersetCard.mp (hG h)).2
      (hc e h) (hdg e h) (hfg e h)
    have hbk : (big C D F).card ≤ k := by
      by_contra! hh
      have := size_swap C D F
      have hs : (small C D F).card < D.card := by omega
      have hsv : small C D F ⊆ V := by unfold small; grind
      have hsm : small C D F ∈ S := by
        refine mem_filter.mpr ⟨mem_powerset.mpr hsv,⟨hsv,by omega,?_,
          fun e h => (hex e h).2⟩,fun sub => ?_⟩
        · rw [disjoint_left] at hdy hfd ⊢
          unfold small; grind
        · have := card_le_card sub; omega
      exact hs.not_ge (hmin _ hsm)
    refine ⟨big C D F,?_,hbk,?_,fun e h => (hex e h).1⟩
    · unfold big; grind
    · rw [disjoint_left] at hci hdy hfd ⊢
      unfold big; grind
  · obtain ⟨b,hb⟩ := card_pos.mp hpos
    have no (Z : Labels) : ¬ Feasible V G k (Y ∪ Z) := by
      rintro ⟨D,hd,hk,hdx,hg⟩
      exact h ⟨D,hd,hk,hdx.mono_right subset_union_left,hg⟩
    exact ⟨b,hb,fun Z _ => iff_of_false (no _) (no _)⟩

lemma diag_forces (hG : G ⊆ V.powersetCard 2) (hn : V.card = 2*k)
    (ha : alt V G k ≠ 0) (hcv : C ⊆ V) (hck : C.card ≤ k) (hc : CV G C) :
    C.card = k ∧ CV G (V \ C) := by
  by_contra hh
  let I := V \ C
  have hI : I.card = V.card - C.card := card_sdiff_of_subset hcv
  have hi : k ≤ I.card := by omega
  have hbad : I.card = k → ¬ CV G I := fun he h => hh ⟨by omega,h⟩
  have hci : Disjoint C I := disjoint_sdiff
  have hpos : 0 < I.card := by
    by_contra! hn'
    have hzero : V = ∅ := card_eq_zero.mp (by omega)
    have eq : C = I := by unfold I; grind
    exact hbad (by omega) (eq ▸ hc)
  have hu : C ∪ I = V := union_sdiff_of_subset hcv
  apply ha
  unfold alt
  conv_lhs => arg 1; rw [← hu]
  rw [split_sum C I hci]
  refine sum_eq_zero fun Y hy => ?_
  obtain ⟨b,hb,hfree⟩ := free_diag hG hc hpos hi hci (mem_powerset.mp hy) hbad
  rw [← insert_erase hb, sum_powerset_insert (notMem_erase b I), ← sum_add_distrib]
  refine sum_eq_zero fun Z hz => ?_
  have hzi := mem_powerset.mp hz
  have hb' : b ∉ Y ∪ Z := by
    rw [mem_powerset] at hy
    rw [disjoint_left] at hci
    grind
  rw [hfree Z (hzi.trans (erase_subset _ _)),union_insert,card_insert_of_notMem hb',
    pow_succ]; ring

def weight (V : Labels) (G : Graph) : ℤ :=
  if V.card = 2*(V.card/2) then alt V G (V.card/2) else 0

lemma weight_even (hn : V.card = 2*k) : weight V G = alt V G k := by
  simp [weight,hn]

theorem support (hg : G ⊆ V.powersetCard 2) (hw : weight V G ≠ 0) :
    Large V G ∧ ∃ C ⊆ V, Proper V G C := by
  unfold weight at hw
  split at hw
  · rename_i hn
    constructor
    · intro C hv hc
      by_cases hk : C.card ≤ V.card/2
      · have := (diag_forces hg hn hw hv hk hc).1; omega
      · omega
    · by_cases h : Feasible V G (V.card/2) ∅
      · obtain ⟨C,hv,hk,_,hc⟩ := h
        exact ⟨C,hv,hc,(diag_forces hg hn hw hv hk hc).2⟩
      apply False.elim (hw _)
      refine sum_eq_zero fun X _ => ?_
      have h' : ¬ Feasible V G (V.card/2) X := by
        rintro ⟨C,hv,hk,_,hc⟩
        exact h ⟨C,hv,hk,by simp,hc⟩
      simp [bit,h']
  · contradiction

lemma balanced (hl : Large V G) (hc : C ⊆ V) (hp : Proper V G C) :
    V.card = 2*C.card := by
  have h₁ := hl _ hc hp.1
  have h₂ := hl _ sdiff_subset hp.2
  rw [card_sdiff_of_subset hc] at h₂
  have := card_le_card hc
  omega

-- Feasibility splits on two disjoint graphs when both consume their
-- full half-budgets.
lemma restrict_cv (hg : G ⊆ V.powersetCard 2) (hc : CV G C) :
    CV G (C ∩ V) := by
  intro e he
  obtain ⟨v,hv,hvc⟩ := hc e he
  exact ⟨v,hv,mem_inter.mpr ⟨hvc,(mem_powersetCard.mp (hg he)).1 hv⟩⟩

lemma cv_mono (h : C ⊆ I) (hc : CV G C) : CV G I := by
  intro e he
  obtain ⟨v,hv,hvc⟩ := hc e he
  exact ⟨v,hv,h hvc⟩

lemma split_card (hd : Disjoint V W) (hs : C ⊆ V ∪ W) :
    (C ∩ V).card + (C ∩ W).card = C.card := by
  rw [← card_union_of_disjoint (hd.mono inter_subset_right inter_subset_right)]
  congr 1; grind

lemma split_feas {a b : ℕ} (hd : Disjoint V W) (hg : G ⊆ V.powersetCard 2)
    (hh : H ⊆ W.powersetCard 2) (hl : Large V G) (hr : Large W H)
    (ha : V.card = 2*a) (hb : W.card = 2*b)
    {X Y : Labels} (hx : X ⊆ V) (hy : Y ⊆ W) :
    Feasible (V ∪ W) (G ∪ H) (a+b) (X ∪ Y) ↔ Feasible V G a X ∧ Feasible W H b Y := by
  constructor
  · rintro ⟨C,hc,hk,hx',hf⟩
    have h₁ := restrict_cv hg (C := C) (fun e he => hf e (mem_union_left _ he))
    have h₂ := restrict_cv hh (C := C) (fun e he => hf e (mem_union_right _ he))
    have := hl _ inter_subset_right h₁
    have := hr _ inter_subset_right h₂
    have := split_card hd hc
    exact ⟨⟨_,inter_subset_right,by omega,hx'.mono inter_subset_left subset_union_left,h₁⟩,
      ⟨_,inter_subset_right,by omega,hx'.mono inter_subset_left subset_union_right,h₂⟩⟩
  · rintro ⟨⟨A,ha',hk,hdx,hA⟩,⟨B,hb',hj,hdy,hB⟩⟩
    refine ⟨A ∪ B,by grind,(card_union_le _ _).trans (by omega),?_,?_⟩
    · rw [disjoint_left] at hd hdx hdy ⊢; grind
    · intro e he
      rcases mem_union.mp he with he|he
      · exact cv_mono subset_union_left hA e he
      · exact cv_mono subset_union_right hB e he
#print axioms support

lemma join_cv {A B : Labels} (ha : CV G A) (hb : CV H B) :
    CV (G ∪ H) (A ∪ B) := by
  intro e he
  rcases mem_union.mp he with he|he
  · exact cv_mono subset_union_left ha e he
  · exact cv_mono subset_union_right hb e he

lemma part_large (hd : Disjoint V W) (hg : G ⊆ V.powersetCard 2)
    (hh : H ⊆ W.powersetCard 2) (hw : weight (V ∪ W) (G ∪ H) ≠ 0) :
    Large V G ∧ ∃ a, V.card = 2*a := by
  have hall : G ∪ H ⊆ (V ∪ W).powersetCard 2 :=
    union_subset (hg.trans (powersetCard_mono subset_union_left))
      (hh.trans (powersetCard_mono subset_union_right))
  obtain ⟨hl,C,hc,hp⟩ := support hall hw
  have takeW (D : Labels) (h : CV (G ∪ H) D) : CV H (D ∩ W) :=
    restrict_cv hh (fun e he => h e (mem_union_right _ he))
  have lift (A : Labels) (hA : A ⊆ V) (hav : CV G A) (D : Labels)
      (hD : CV (G ∪ H) D) :
      V.card + W.card ≤ 2*(A.card + (D ∩ W).card) := by
    have h := hl _ (union_subset_union hA inter_subset_right) (join_cv hav (takeW D hD))
    rw [card_union_of_disjoint hd,card_union_of_disjoint (hd.mono hA inter_subset_right)] at h
    exact h
  have hvg : Large V G := by
    intro A hv ha
    have h₁ := lift A hv ha C hp.1
    have h₂ := lift A hv ha _ hp.2
    have eq : ((V ∪ W) \ C) ∩ W = W \ (C ∩ W) := by grind
    rw [eq,card_sdiff_of_subset inter_subset_right] at h₂
    have := card_le_card (show C ∩ W ⊆ W from inter_subset_right)
    omega
  refine ⟨hvg,_,balanced hvg (show C ∩ V ⊆ V from inter_subset_right) ⟨?_,?_⟩⟩
  · exact restrict_cv hg (fun e he => hp.1 e (mem_union_left _ he))
  · rw [show V \ (C ∩ V) = ((V ∪ W) \ C) ∩ V by grind]
    exact restrict_cv hg (fun e he => hp.2 e (mem_union_left _ he))

lemma weight_mul (hd : Disjoint V W) (hg : G ⊆ V.powersetCard 2)
    (hh : H ⊆ W.powersetCard 2) :
    weight (V ∪ W) (G ∪ H) = weight V G * weight W H := by
  have parts (A : Labels) (B : Graph) (hB : B ⊆ A.powersetCard 2)
      (h : weight A B ≠ 0) : Large A B ∧ ∃ a, A.card = 2*a := by
    obtain ⟨hl,C,hc,hp⟩ := support hB h
    exact ⟨hl,_,balanced hl hc hp⟩
  have pair : (Large V G ∧ ∃ a, V.card = 2*a) ∧ (Large W H ∧ ∃ b, W.card = 2*b) ∨
      weight (V ∪ W) (G ∪ H) = weight V G * weight W H := by
    by_cases h : weight (V ∪ W) (G ∪ H) = 0
    · by_cases h₁ : weight V G = 0
      · right; simp [h,h₁]
      by_cases h₂ : weight W H = 0
      · right; simp [h,h₂]
      exact Or.inl ⟨parts _ _ hg h₁,parts _ _ hh h₂⟩
    · left
      exact ⟨part_large hd hg hh h,part_large hd.symm hh hg
        (by rw [union_comm W V,union_comm H G]; exact h)⟩
  rcases pair with ⟨⟨hl,a,ha⟩,hr,b,hb⟩|h
  · have ht : (V ∪ W).card = 2*(a+b) := by rw [card_union_of_disjoint hd]; omega
    rw [weight_even ht,weight_even ha,weight_even hb]
    unfold alt
    rw [split_sum _ _ hd,sum_mul]
    refine sum_congr rfl fun X hx => ?_
    rw [mul_sum]
    refine sum_congr rfl fun Y hy => ?_
    have hx' := mem_powerset.mp hx
    have hy' := mem_powerset.mp hy
    rw [card_union_of_disjoint (hd.mono hx' hy'),pow_add,
      split_feas hd hg hh hl hr ha hb hx' hy']
    by_cases hxv : Feasible V G a X <;> by_cases hyv : Feasible W H b Y <;>
      simp [bit,hxv,hyv]
  · exact h

-- Closed U defines a split with no edge crossing the cut.
def ClosedCut (V : Labels) (G : Graph) (U : Labels) : Prop :=
  ∀ e ∈ G, e ⊆ U ∨ e ⊆ V \ U

def flipSide (C U : Labels) := (C \ U) ∪ (U \ C)

lemma switch_iff (hg : G ⊆ V.powersetCard 2) (hp : Proper V G C) (_hu : U ⊆ V) :
    Proper V G (flipSide C U) ↔ ClosedCut V G U := by
  have each (e) (he : e ∈ G) :
      (Hits (flipSide C U) e ∧ Hits (V \ flipSide C U) e) ↔ (e ⊆ U ∨ e ⊆ V \ U) := by
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp (hg he)
    have h₁ := hp.1 e he
    have h₂ := hp.2 e he
    obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp hc
    simp [flipSide,Hits] at h₁ h₂ hs ⊢
    grind
  exact ⟨fun h e he => (each e he).mp ⟨h.1 e he,h.2 e he⟩,fun h =>
    ⟨fun e he => ((each e he).mpr (h e he)).1,fun e he => ((each e he).mpr (h e he)).2⟩⟩

theorem unmark (hg : G ⊆ V.powersetCard 2) :
    (∑ C ∈ V.powerset, if Proper V G C then weight V G else 0) =
    ∑ U ∈ V.powerset, if ClosedCut V G U then weight V G else 0 := by
  by_cases hw : weight V G = 0
  · simp [hw]
  obtain ⟨_,C,hc,hp⟩ := support hg hw
  have hs (U) (hu : U ∈ V.powerset) : flipSide C U ∈ V.powerset := by
    simp only [mem_powerset,flipSide] at *; grind
  have hinv (U : Labels) : flipSide C (flipSide C U) = U := by unfold flipSide; grind
  symm
  apply sum_bij' (fun U _ => flipSide C U) (fun U _ => flipSide C U)
  · exact hs
  · exact hs
  · exact fun U _ => hinv U
  · exact fun U _ => hinv U
  · intro U hu; rw [switch_iff hg hp (mem_powerset.mp hu)]
#print axioms weight_mul
#print axioms unmark
end VC.Wave
