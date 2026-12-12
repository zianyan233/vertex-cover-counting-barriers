import Mathlib

/-!
A rank obstruction for an arbitrary balanced split of a specified grid of
edge bits. All constants, both signs of the predicate and both orientations
of the grid are allowed.
-/
open Finset
open scoped Classical
namespace Barrier

theorem zeta_cost {Q : Type} [Fintype Q] {d : ℕ}
    (a b : Finset Q → Fin d → ℚ)
    (h : ∀ X Y, (∑ i, a X i * b Y i) = if X ⊆ Y then 0 else 1) :
    2^Fintype.card Q ≤ d+1 := by
  let A : Matrix (Finset Q) (Option (Fin d)) ℚ := Matrix.of fun X i =>
    match i with | none => 1 | some j => -a X j
  let B : Matrix (Option (Fin d)) (Finset Q) ℚ := Matrix.of fun i Y =>
    match i with | none => 1 | some j => b Y j
  have hz (X Y : Finset Q) : (A*B) X Y = if X ⊆ Y then 1 else 0 := by
    simp [Matrix.mul_apply,Fintype.sum_option,A,B,sum_neg_distrib,h]
    split <;> norm_num
  have li : LinearIndependent ℚ (A * B).row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc S
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      have e := congrFun hc S
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.row_apply,hz,Pi.zero_apply] at e
      rw [sum_eq_single S] at e
      · simpa using e
      · intro X _ hne
        by_cases hx : X ⊆ S
        · rw [ih X (Finset.ssubset_iff_subset_ne.mpr ⟨hx,hne⟩),zero_mul]
        · simp [hx]
      · simp
  have r := (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width
  rw [li.rank_matrix] at r
  simpa using r

variable {A : Type} [AddCommGroup A] [Fintype A]
abbrev Grid (A : Type) := A × A
def flip (t : A) (z : Grid A) : Grid A := (t-z.1,z.2)
omit [Fintype A] in
@[simp] theorem invol (t : A) (z : Grid A) : flip t (flip t z) = z := by simp [flip]

-- p marks one side of the partition.
noncomputable def cross (p : Grid A → Prop) (t : A) :=
  univ.filter fun z => p z ∧ ¬ p (flip t z)
def tr (p : Grid A → Prop) (z : Grid A) := p z.swap
noncomputable def countSide (p : Grid A → Prop) := (univ.filter p).card
noncomputable def turns (p : Grid A → Prop) := ∑ t, (cross p t).card

lemma turns_eq (p : Grid A → Prop) :
    turns p = ∑ z, ∑ a : A, if p z ∧ ¬p (a,z.2) then 1 else 0 := by
  unfold turns cross
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  exact Fintype.sum_equiv (Equiv.subRight z.1) _ _ (by intro t; rfl)

lemma path_bound (p : Grid A → Prop) :
    countSide p * countSide (fun z => ¬p z) ≤
      Fintype.card A * turns p + Fintype.card A * turns (tr p) := by
  let f (z w : Grid A) := if p z ∧ ¬p w then 1 else 0
  have paths : countSide p * countSide (fun z => ¬p z) = ∑ z, ∑ w, f z w := by
    unfold countSide
    rw [card_filter,card_filter,sum_mul]
    apply sum_congr rfl; intro z _
    rw [mul_sum]; apply sum_congr rfl; intro w _
    unfold f; split_ifs <;> simp_all
  have first : (∑ z : Grid A, ∑ w : Grid A, f z (w.1,z.2)) =
      Fintype.card A * turns p := by
    rw [turns_eq, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [Fintype.sum_prod_type,mul_sum]
    simp [f]
  have second : (∑ z : Grid A, ∑ w : Grid A, f (w.1,z.2) w) =
      Fintype.card A * turns (tr p) := by
    rw [sum_comm,turns_eq,mul_sum]
    simp only [Grid,Fintype.sum_prod_type,f,tr,Prod.swap_prod_mk]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum,sum_comm]
    change (∑ _y : A, ∑ x : A, ∑ j : A, f (i,j) (i,x)) =
      Fintype.card A * ∑ j : A, ∑ x : A, f (i,j) (i,x)
    rw [sum_const,card_univ,smul_eq_mul,sum_comm]
  rw [paths,←first,←second,←sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  rw [←sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  unfold f; split_ifs <;> first | omega | grind

theorem many_crossings (p : Grid A → Prop)
    (bal : (Fintype.card A)^4 ≤ 5 * (countSide p * countSide (fun z => ¬p z))) :
    ∃ q, (q = p ∨ q = tr p) ∧ ∃ t, Fintype.card A ^ 2 ≤ 10 * (cross q t).card := by
  by_contra! h
  let m := Fintype.card A
  have bound (q : Grid A → Prop) (he : q = p ∨ q = tr p) : 10 * turns q < m*m^2 := by
    unfold turns
    rw [mul_sum]
    have hsum := sum_lt_sum_of_nonempty (univ_nonempty (α := A))
      (f := fun t => 10 * (cross q t).card) (g := fun _ => m^2) (fun i _ => h q he i)
    simpa [m] using hsum
  have hb := path_bound p
  have hm : 0 < m := Fintype.card_pos
  have h₁ := Nat.mul_lt_mul_of_pos_left (bound p (.inl rfl)) hm
  have h₂ := Nat.mul_lt_mul_of_pos_left (bound (tr p) (.inr rfl)) hm
  change m^4 ≤ _ at bal
  change _ ≤ m * _ + m * _ at hb
  linarith
#print axioms many_crossings
#print axioms zeta_cost

-- The complement consists of a matching on the row vertices, no edges
-- between columns and cross edges given by M. Add s universal vertices.
-- This asks for an independent set in the original graph of size s+3.
def success (t : A) (s : ℕ) (M : Grid A → Prop) : Prop :=
  ∃ (R C : Finset A) (U : Finset (Fin s)),
    s+3 ≤ R.card + C.card + U.card ∧
    (∀ i ∈ R, ∀ j ∈ R, i ≠ j → j = t-i) ∧
    (∀ i ∈ C, ∀ j ∈ C, i = j) ∧
    (∀ i ∈ R, ∀ j ∈ C, M (i,j))

omit [Fintype A] in
lemma triangle (t : A) (s : ℕ) (M : Grid A → Prop) :
    success t s M ↔ ∃ z, z ≠ flip t z ∧ M z ∧ M (flip t z) := by
  constructor
  · rintro ⟨R,C,U,hs,hr,hc,hm⟩
    have hu : U.card ≤ s := by simpa using U.card_le_univ
    have hc' := card_le_one.mpr hc
    have hr' : R.card ≤ 2 := by
      by_contra! h
      obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := two_lt_card.mp h
      exact hbc ((hr a ha b hb hab).trans (hr a ha c hc hac).symm)
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < R.card by omega)
    obtain ⟨c,hc⟩ := card_pos.mp (show 0 < C.card by omega)
    have he : flip t (a,c) = (b,c) := by simp [flip,hr a ha b hb hab]
    exact ⟨(a,c),by rw [he]; simp [hab],hm a ha c hc,he.symm ▸ hm b hb c hc⟩
  · rintro ⟨⟨i,j⟩,hne,h,h'⟩
    simp [flip] at hne h'
    refine ⟨{i,t-i},{j},univ,?_,?_,by simp,?_⟩
    · simp [hne]; omega
    · simp
    · simp [h,h']

-- Rows of the matrix are red assignments, columns are blue assignments.
-- Only the indicated crossing cells are used.
noncomputable def input (p : Grid A → Prop) (t : A) (X Y : Finset ↥(cross p t))
    (z : Grid A) : Prop :=
  (∃ a ∈ X, a.val = z) ∨ (∃ a : ↥(cross p t), a ∉ Y ∧ flip t a.val = z)

lemma colors {p : Grid A → Prop} {t : A} (a : ↥(cross p t)) :
    p a.val ∧ ¬ p (flip t a.val) := (mem_filter.mp a.property).2

lemma separation (p : Grid A → Prop) (t : A) (X X' Y Y' : Finset ↥(cross p t))
    (z : Grid A) :
    (p z → (input p t X Y z ↔ input p t X Y' z)) ∧
    (¬p z → (input p t X Y z ↔ input p t X' Y z)) := by
  have h₁ (hs : p z) (a : ↥(cross p t)) : flip t a.val ≠ z := by
    intro he; exact (colors a).2 (he.symm ▸ hs)
  have h₂ (hs : ¬p z) (a : ↥(cross p t)) : a.val ≠ z := by
    intro he; exact hs (he ▸ (colors a).1)
  constructor <;> intro hz
  · simp [input,h₁ hz]
  · simp [input,h₂ hz]

lemma witness (p : Grid A → Prop) (t : A) (s : ℕ) (X Y : Finset ↥(cross p t)) :
    success t s (input p t X Y) ↔ ¬X ⊆ Y := by
  rw [triangle,not_subset]
  have aux (z : Grid A) (h : input p t X Y z) (h' : input p t X Y (flip t z))
      (hz : p z) : ∃ a ∈ X, a ∉ Y := by
    obtain (⟨a,ha,rfl⟩ | ⟨a,_,rfl⟩) := h
    · obtain (⟨b,_,he⟩ | ⟨b,hb,he⟩) := h'
      · exact ((colors a).2 (he ▸ (colors b).1)).elim
      · have hab : b = a := Subtype.ext (by simpa using congrArg (flip t) he)
        exact ⟨a,ha,hab ▸ hb⟩
    · exact ((colors a).2 hz).elim
  constructor
  · rintro ⟨z,_,h,h'⟩
    by_cases hz : p z
    · exact aux z h h' hz
    have hf : p (flip t z) := by
      rcases h with ⟨a,_,rfl⟩|⟨a,_,rfl⟩
      · exact (hz (colors a).1).elim
      · rw [invol]; exact (colors a).1
    exact aux _ h' (by simpa using h) hf
  · rintro ⟨a,ha,hb⟩
    refine ⟨a.val,?_,Or.inl ⟨a,ha,rfl⟩,Or.inr ⟨a,hb,rfl⟩⟩
    intro he; exact (colors a).2 (he ▸ (colors a).1)

def SplitCost (p : Grid A → Prop) (s : ℕ) (d : ℕ) : Prop :=
  ∀ t, ∃ a b : (Grid A → Prop) → Fin d → ℚ,
    (∀ M N, (∀ z, p z → (M z ↔ N z)) → a M = a N) ∧
    (∀ M N, (∀ z, ¬p z → (M z ↔ N z)) → b M = b N) ∧
    (∀ M, (∑ i, a M i * b M i) = if success t s M then 1 else 0)

lemma lower (p : Grid A → Prop) (s d : ℕ) (h : SplitCost p s d) (t : A) :
    2^(cross p t).card ≤ d+1 := by
  obtain ⟨a,b,ha,hb,hf⟩ := h t
  have z := zeta_cost (Q := ↥(cross p t))
    (fun X => a (input p t X ∅)) (fun Y => b (input p t ∅ Y)) (by
      intro X Y
      have ha' := ha (input p t X ∅) (input p t X Y)
        (fun z => (separation p t X X ∅ Y z).1)
      have hb' := hb (input p t ∅ Y) (input p t X Y)
        (fun z => (separation p t ∅ X Y Y z).2)
      rw [ha',hb',hf,witness]; by_cases hx : X ⊆ Y <;> simp [hx])
  simpa using z

theorem balanced_rank_bound (p : Grid A → Prop) (s d : ℕ)
    (bal : (Fintype.card A)^4 ≤ 5 * (countSide p * countSide (fun z => ¬p z)))
    (row : SplitCost p s d) (col : SplitCost (tr p) s d) :
    2^((Fintype.card A)^2 / 10) ≤ d+1 := by
  obtain ⟨q,hq,t,ht⟩ := many_crossings p bal
  have hx : SplitCost q s d := by rcases hq with rfl|rfl <;> assumption
  exact le_trans (Nat.pow_le_pow_right (by decide) (show (Fintype.card A)^2 / 10 ≤
    (cross q t).card by omega)) (lower q s d hx t)
#print axioms balanced_rank_bound
end Barrier

namespace Barrier
open Finset
open scoped Classical

-- A binary layout of edge variables. A leaf for a non-grid bit has weight zero.
variable {A : Type} [AddCommGroup A] [Fintype A]

inductive Layout (A : Type) [Fintype A] where
  | leaf (p : Grid A → Prop) (h : countSide p ≤ 1)
  | join (l r : Layout A)

def side : Layout A → Grid A → Prop
  | .leaf p _ => p
  | .join l r => fun z => side l z ∨ side r z

def width (p : Grid A → Prop) (s d : ℕ) : Prop :=
  SplitCost p s d ∧ SplitCost (tr p) s d

def fits (s d : ℕ) : Layout A → Prop
  | .leaf p _ => width p s d
  | .join l r => width (side (.join l r)) s d ∧ fits s d l ∧ fits s d r

omit [AddCommGroup A] in
lemma side_size (l r : Layout A) :
    countSide (side (.join l r)) ≤ countSide (side l) + countSide (side r) := by
  unfold countSide
  have e : univ.filter (side (.join l r)) =
      univ.filter (side l) ∪ univ.filter (side r) := by
    ext z; rw [mem_filter,mem_union,mem_filter,mem_filter]; simp [side]
  rw [e]; exact card_union_le _ _

theorem layout_bound (hm : 2 ≤ Fintype.card A) (s d : ℕ) (T : Layout A)
    (ht : fits s d T) (hc : Fintype.card A ^ 2 ≤ 3 * countSide (side T)) :
    2^((Fintype.card A)^2 / 10) ≤ d+1 := by
  let N := Fintype.card A ^ 2
  have finish (p : Grid A → Prop) (hw : width p s d)
      (h₁ : N ≤ 3 * countSide p) (h₂ : 3 * countSide p ≤ 2*N) :
      2^((Fintype.card A)^2 / 10) ≤ d+1 := by
    apply balanced_rank_bound p s d _ hw.1 hw.2
    have eq : countSide p + countSide (fun z => ¬p z) = N := by
      unfold countSide
      rw [card_filter_add_card_filter_not]
      simp [Grid,N,pow_two]
    rw [show Fintype.card A ^ 4 = N^2 by dsimp [N]; ring]
    have h₃ : N ≤ 3 * countSide (fun z => ¬p z) := by omega
    have hpos : (0:ℤ) ≤ ((3:ℤ)*countSide p-N)*(3*countSide (fun z => ¬p z)-N) :=
      mul_nonneg (by omega) (by omega)
    zify at eq ⊢
    nlinarith [congrArg (fun x : ℤ => x * N) eq, sq_nonneg (N:ℤ)]
  induction T with
  | leaf p hp =>
    have hN : 4 ≤ N := by dsimp [N]; nlinarith
    change N ≤ 3 * countSide p at hc
    omega
  | join l r il ir =>
    obtain ⟨hw,hl,hr⟩ := ht
    by_cases h : N ≤ 3 * countSide (side l)
    · exact il hl h
    by_cases h' : N ≤ 3 * countSide (side r)
    · exact ir hr h'
    have := side_size l r
    exact finish _ hw hc (by omega)
#print axioms layout_bound
end Barrier

namespace Barrier
open Finset
open scoped Classical

-- Every term specifies a rational constant and one factor per grid bit.
-- This includes intersections of arbitrary edge restrictions.
variable {A : Type} [AddCommGroup A] [Fintype A]
def products (A : Type) [AddCommGroup A] [Fintype A] (s d : ℕ) : Prop :=
  ∀ t : A, ∃ (c : Fin d → ℚ) (w : Fin d → Grid A → Prop → ℚ),
    ∀ M : Grid A → Prop, (∑ i, c i * ∏ z, w i z (M z)) = if success t s M then 1 else 0

lemma products_split {s d : ℕ} (h : products A s d) (p : Grid A → Prop) :
    SplitCost p s d := by
  intro t
  obtain ⟨c,w,hw⟩ := h t
  refine ⟨(fun M i => c i * ∏ z ∈ univ.filter p, w i z (M z)),
    (fun M i => ∏ z ∈ univ.filter (fun z => ¬p z), w i z (M z)),?_,?_,?_⟩
  · intro M N he; funext i
    apply congrArg (fun q : ℚ => c i*q)
    refine prod_congr rfl fun z hz => ?_
    rw [he z (mem_filter.mp hz).2]
  · intro M N he; funext i
    refine prod_congr rfl fun z hz => ?_
    rw [he z (mem_filter.mp hz).2]
  · intro M
    rw [← hw M]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_assoc,prod_filter_mul_prod_filter_not]

theorem product_bound (A : Type) [AddCommGroup A] [Fintype A] (s d : ℕ)
    (h : products (ZMod 2 × A) s d) : 2^(2*(Fintype.card A)^2) ≤ d+1 := by
  let p (z : Grid (ZMod 2 × A)) := z.1.1 = 0
  let t : ZMod 2 × A := (1,0)
  have eq : cross p t = univ.filter p := by
    ext z
    simp only [cross,mem_filter,mem_univ,true_and]
    refine and_iff_left_of_imp fun hz => ?_
    change ¬ (1 : ZMod 2) - z.1.1 = 0
    change z.1.1 = 0 at hz
    rw [hz,sub_zero]; decide
  have size : (cross p t).card = 2*(Fintype.card A)^2 := by
    rw [eq,card_filter]
    simp only [Grid,Fintype.sum_prod_type]
    rw [sum_eq_single (0 : ZMod 2)]
    · simp [ZMod.card]; ring
    · intro i _ hi; simp [hi]
    · simp
  rw [← size]
  exact lower _ _ _ (products_split h p) t

theorem orbit_bound (A : Type) [AddCommGroup A] [Fintype A] (s n d g : ℕ)
    (h : products (ZMod 2 × A) s d) (cap : d ≤ g * n.factorial) :
    2^(2*(Fintype.card A)^2) ≤ g * n.factorial + 1 :=
  le_trans (product_bound A s d h) (by omega)
#print axioms product_bound
#print axioms orbit_bound
end Barrier
