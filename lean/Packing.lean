import Active

/-! Bounds used in the encoding of surviving graphs. -/
open Finset
open scoped Classical
noncomputable section
namespace VC.Wave

def nbr (G : Graph) (U : Labels) (v : ℕ) :=
  U.filter fun w => ({v,w} : Labels) ∈ G

def pool (G : Graph) (U F : Labels) :=
  U.filter fun w => ∀ v ∈ F, ({v,w} : Labels) ∉ G

def low (G : Graph) (U : Labels) (t : ℕ) :=
  U.filter fun v => (nbr G U v).card < t

variable {G : Graph} {U S : Labels} {t : ℕ}

-- Every independent S is inside a low-degree set encoded by at most q
-- vertices. Its decoder only needs edges inside U.
theorem fingerprint (q : ℕ) (hu : U.card ≤ q*t) (hs : S ⊆ U)
    (hi : ∀ v ∈ S, ∀ w ∈ S, ({v,w} : Labels) ∉ G) :
    ∃ F ⊆ S, F.card ≤ q ∧ S ⊆ low G (pool G U F) t := by
  induction q generalizing U with
  | zero =>
    have he : U = ∅ := card_eq_zero.mp (by simpa using hu)
    have hz : S = ∅ := by grind
    exact ⟨∅,empty_subset _,le_rfl,by simp [hz]⟩
  | succ q ih =>
    by_cases hall : ∀ v ∈ S, (nbr G U v).card < t
    · refine ⟨∅,empty_subset _,by simp,?_⟩
      simp only [pool,notMem_empty,IsEmpty.forall_iff,implies_true,filter_true]
      exact fun v hv => mem_filter.mpr ⟨hs hv,hall v hv⟩
    push Not at hall
    obtain ⟨v,hv,hdeg⟩ := hall
    let W := U \ nbr G U v
    have hW : W.card ≤ q*t := by
      dsimp [W]
      rw [card_sdiff_of_subset (show nbr G U v ⊆ U from filter_subset _ _)]
      rw [Nat.succ_mul] at hu; omega
    have hw : S ⊆ W := by
      intro w hw'
      exact mem_sdiff.mpr ⟨hs hw',fun h => hi v hv w hw' (mem_filter.mp h).2⟩
    obtain ⟨F,hf,hq,hc⟩ := ih hW hw
    have he : pool G U (insert v F) = pool G W F := by
      ext w; simp [pool,W,nbr]; tauto
    exact ⟨insert v F,insert_subset_iff.mpr ⟨hv,hf⟩,
      (card_insert_le _ _).trans (by omega),he.symm ▸ hc⟩

theorem low_degree (G : Graph) (U : Labels) (t : ℕ) :
    ∀ v ∈ low G U t, (nbr G (low G U t) v).card < t := by
  intro v hv
  apply lt_of_le_of_lt _ (mem_filter.mp hv).2
  apply card_le_card
  intro w hw
  obtain ⟨h,h'⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨(mem_filter.mp h).1,h'⟩

lemma all_mass (C : Labels) : ∑ X ∈ C.powerset, (4:ℕ)^X.card = 5^C.card := by
  induction C using Finset.induction_on with
  | empty => simp
  | @insert v C hv ih =>
    rw [sum_powerset_insert hv,card_insert_of_notMem hv,pow_succ]
    have he (X : Labels) (hx : X ∈ C.powerset) : (4:ℕ)^(insert v X).card = 4^X.card * 4 := by
      rw [card_insert_of_notMem (fun h => hv (mem_powerset.mp hx h)),pow_succ]
    rw [sum_congr rfl he,← sum_mul,ih]; ring

-- Number of choices on C for the non-neighbors of an outside active
-- vertex, if at least h of them must be selected.
theorem tail_choices (C : Labels) (h : ℕ) :
    (C.powerset.filter (fun X => h ≤ X.card)).card * 4^h ≤ 5^C.card := by
  rw [← all_mass,← smul_eq_mul,← sum_const]
  refine le_trans (sum_le_sum (g := fun X => (4:ℕ)^X.card) ?_)
    (sum_le_sum_of_subset (filter_subset _ _))
  intro X hX
  exact Nat.pow_le_pow_right (by decide) (mem_filter.mp hX).2

-- Savings from unioning a new r-set which adds a fresh block of size d.
theorem growth_step (r z d : ℚ) (hz : 0 ≤ z) (hd : 0 ≤ d) :
    r*(z+d) - (z+d)^2/2 ≤ (r*z-z^2/2) + (r*d-d^2/2) := by
  nlinarith [mul_nonneg hz hd]

def savings (r s u : ℚ) :=
  s^2/2 + r*(u-s) - (u-s)^2/2 + (2*r-u)*(2*r-4*s/3)

-- This is the leading quadratic part. t-sized rounding losses and
-- fingerprint lengths are accounted for separately.
theorem packing_bound (r s u : ℚ) (hr : 0 ≤ r) (hs : r ≤ s)
    (hu : s ≤ u) (hm : u ≤ 2*r) : r^2 ≤ savings r s u := by
  have left : 0 ≤ savings r s s - r^2 := by
    unfold savings
    nlinarith [sq_nonneg (11*s-14*r),sq_nonneg r]
  have right : 0 ≤ savings r s (2*r) - r^2 := by
    unfold savings
    nlinarith [mul_nonneg hr (sub_nonneg.mpr hs)]
  by_cases h : s = 2*r
  · have e : u = s := by linarith
    rw [e]; linarith
  have hp : 0 < 2*r-s := sub_pos.mpr (lt_of_le_of_ne (hu.trans hm) h)
  have e : (2*r-s)*(savings r s u-r^2) =
      (2*r-u)*(savings r s s-r^2) + (u-s)*(savings r s (2*r)-r^2) +
      (2*r-s)*(2*r-u)*(u-s)/2 := by unfold savings; ring
  have h1 := sub_nonneg.mpr hm
  have h2 := sub_nonneg.mpr hu
  have hn : 0 ≤ (2*r-s)*(savings r s u-r^2) := by
    rw [e]; positivity
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hn hp)

-- The leading bound cannot increase at smaller budget and size.
theorem smaller_base (m b n k : ℚ) (hm : 0 ≤ m) (hn : m ≤ n)
    (hk : b ≤ k) (hkn : k ≤ n) (h : n ≤ 2*k) :
    m^2/2 - (m-b)^2 ≤ n^2/2 - (n-k)^2 := by
  by_cases hmk : m ≤ k
  · nlinarith [sq_nonneg (m-b),mul_nonneg (sub_nonneg.mpr hkn)
      (show 0 ≤ 3*k-n by linarith), mul_nonneg (sub_nonneg.mpr hmk) (show 0 ≤ k+m by linarith)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ 2*m-k-b by linarith),
      mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ 4*k-n-m by linarith)]

#print axioms fingerprint
#print axioms low_degree
#print axioms tail_choices
#print axioms growth_step
#print axioms packing_bound
#print axioms smaller_base
end VC.Wave
