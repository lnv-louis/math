import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-!
# Small rows in half-frequency families

Let `F` be union-closed with every point at most half. If a row `p ∈ F`
has at least as many rows disjoint from it as rows containing it, the
injection `X ↦ X ∪ p` is onto the rows containing `p`. This holds for
`p = {a}` and for `p = {a, b}`. A singleton row splits `F` as a family on
one fewer point times `{∅, {a}}`, so the census can exclude singletons.
-/

namespace Frankl.SmallRows

open Finset

variable {α : Type*} [DecidableEq α]

def UnionClosed (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

def count (F : Finset (Finset α)) (i : α) : ℕ :=
  (F.filter fun A => i ∈ A).card

/-- If at least as many rows avoid `p` as contain it, removing `p` from a
row containing it gives a row. -/
theorem sdiff_mem {F : Finset (Finset α)} (hF : UnionClosed F) {p : Finset α}
    (hp : p ∈ F)
    (hcard : (F.filter fun X => p ⊆ X).card ≤ (F.filter fun X => Disjoint p X).card)
    {Y : Finset α} (hY : Y ∈ F) (hpY : p ⊆ Y) : Y \ p ∈ F := by
  by_contra hYp
  have hsub : (F.filter fun X => Disjoint p X).image (· ∪ p) ⊆
      (F.filter fun X => p ⊆ X).erase Y := by
    intro Z hZ
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hZ
    rw [mem_filter] at hX
    refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨hF X hX.1 p hp, subset_union_right⟩⟩
    rintro rfl
    apply hYp
    rw [union_sdiff_right, sdiff_eq_self_of_disjoint hX.2.symm]
    exact hX.1
  have hinj : Set.InjOn (· ∪ p) (F.filter fun X => Disjoint p X : Set (Finset α)) := by
    intro X hX X' hX' h
    simp only [coe_filter, Set.mem_ofPred_eq] at hX hX'
    have h' : (X ∪ p) \ p = (X' ∪ p) \ p := by simp only at h; rw [h]
    rwa [union_sdiff_right, union_sdiff_right, sdiff_eq_self_of_disjoint hX.2.symm,
      sdiff_eq_self_of_disjoint hX'.2.symm] at h'
  have h1 := (card_le_card hsub).trans_lt (card_erase_lt_of_mem (mem_filter.mpr ⟨hY, hpY⟩))
  rw [card_image_of_injOn hinj] at h1
  omega

theorem card_filter_split (F : Finset (Finset α)) (a : α) :
    count F a + (F.filter fun X => a ∉ X).card = F.card := by
  unfold count
  exact card_filter_add_card_filter_not _

/-- A singleton row with its point at most half: erasing the point keeps
every row in the family. -/
theorem erase_mem_of_singleton {F : Finset (Finset α)} (hF : UnionClosed F) {a : α}
    (ha : {a} ∈ F) (hhalf : 2 * count F a ≤ F.card) {Y : Finset α} (hY : Y ∈ F)
    (haY : a ∈ Y) : Y.erase a ∈ F := by
  have hsplit := card_filter_split F a
  have hc : (F.filter fun X => ({a} : Finset α) ⊆ X).card ≤
      (F.filter fun X => Disjoint ({a} : Finset α) X).card := by
    simp only [singleton_subset_iff, disjoint_singleton_left]
    unfold count at hsplit hhalf
    omega
  have h := sdiff_mem hF ha hc hY (singleton_subset_iff.mpr haY)
  rwa [sdiff_singleton_eq_erase] at h

/-- With a singleton row `{a}` at most half, the rows containing `a` and
the rows avoiding it correspond through `insert a` and `erase a`. -/
theorem card_filter_mem_eq {F : Finset (Finset α)} (hF : UnionClosed F) {a : α}
    (ha : {a} ∈ F) (hhalf : 2 * count F a ≤ F.card) (q : Finset α → Prop) [DecidablePred q]
    (hq : ∀ X, q (insert a X) ↔ q X) :
    (F.filter fun X => a ∈ X ∧ q X).card = (F.filter fun X => a ∉ X ∧ q X).card := by
  refine card_bij' (fun X _ => X.erase a) (fun X _ => insert a X) ?_ ?_ ?_ ?_
  · intro X hX
    simp only [mem_filter] at hX ⊢
    refine ⟨erase_mem_of_singleton hF ha hhalf hX.1 hX.2.1, notMem_erase a X, ?_⟩
    rw [← hq, insert_erase hX.2.1]
    exact hX.2.2
  · intro X hX
    simp only [mem_filter] at hX ⊢
    refine ⟨?_, mem_insert_self a X, (hq X).mpr hX.2.2⟩
    rw [insert_eq, union_comm]
    exact hF X hX.1 {a} ha
  · intro X hX
    exact insert_erase (mem_filter.mp hX).2.1
  · intro X hX
    exact erase_insert (mem_filter.mp hX).2.1

/-- The family of rows avoiding `a` has half the rows. -/
theorem card_eq_two_mul {F : Finset (Finset α)} (hF : UnionClosed F) {a : α}
    (ha : {a} ∈ F) (hhalf : 2 * count F a ≤ F.card) :
    F.card = 2 * (F.filter fun X => a ∉ X).card := by
  have h := card_filter_mem_eq hF ha hhalf (fun _ => True) (fun _ => Iff.rfl)
  simp only [and_true] at h
  have hs := card_filter_split F a
  unfold count at hs
  omega

/-- Every other point has half its count among the rows avoiding `a`, so
those rows are again at most half. -/
theorem count_eq_two_mul {F : Finset (Finset α)} (hF : UnionClosed F) {a : α}
    (ha : {a} ∈ F) (hhalf : 2 * count F a ≤ F.card) {i : α} (hi : i ≠ a) :
    count F i = 2 * count (F.filter fun X => a ∉ X) i := by
  have h := card_filter_mem_eq hF ha hhalf (fun X => i ∈ X) (fun X => by simp [hi])
  have hs := card_filter_add_card_filter_not (s := F.filter fun X => i ∈ X) (fun X => a ∈ X)
  simp only [filter_filter] at hs
  unfold count
  rw [filter_filter]
  have e1 : (F.filter fun X => i ∈ X ∧ a ∈ X) = F.filter fun X => a ∈ X ∧ i ∈ X := by
    ext X; simp [and_comm]
  have e2 : (F.filter fun X => i ∈ X ∧ a ∉ X) = F.filter fun X => a ∉ X ∧ i ∈ X := by
    ext X; simp [and_comm]
  rw [e1, e2] at hs
  omega

theorem unionClosed_filter_notMem {F : Finset (Finset α)} (hF : UnionClosed F) (a : α) :
    UnionClosed (F.filter fun X => a ∉ X) := by
  intro A hA B hB
  simp only [mem_filter] at hA hB ⊢
  exact ⟨hF A hA.1 B hB.1, by simp [hA.2, hB.2]⟩

/-- The rows avoiding `a` keep every other point at most half. -/
theorem half_filter_notMem {F : Finset (Finset α)} (hF : UnionClosed F) {a : α}
    (ha : {a} ∈ F) (hhalf : ∀ i, 2 * count F i ≤ F.card) {i : α} (hi : i ≠ a) :
    2 * count (F.filter fun X => a ∉ X) i ≤ (F.filter fun X => a ∉ X).card := by
  have h1 := count_eq_two_mul hF ha (hhalf a) hi
  have h2 := card_eq_two_mul hF ha (hhalf a)
  have h3 := hhalf i
  omega

/-- Erasing `a` keeps the full row and the separation of other points. -/
theorem erase_mem_filter {F : Finset (Finset α)} (hF : UnionClosed F) {a : α}
    (ha : {a} ∈ F) (hhalf : 2 * count F a ≤ F.card) {X : Finset α} (hX : X ∈ F) :
    X.erase a ∈ F.filter fun X => a ∉ X := by
  refine mem_filter.mpr ⟨?_, notMem_erase a X⟩
  by_cases haX : a ∈ X
  · exact erase_mem_of_singleton hF ha hhalf hX haX
  · rwa [erase_eq_of_notMem haX]

/-- If the rows avoiding `a` are all subsets of `U.erase a`, then `F` is the
power set of `U`. This is the induction step that removes singleton rows
from the census. -/
theorem eq_powerset {F : Finset (Finset α)} (hF : UnionClosed F) {a : α}
    (ha : {a} ∈ F) {U : Finset α} (hFU : ∀ X ∈ F, X ⊆ U)
    (hG : (F.filter fun X => a ∉ X) = (U.erase a).powerset) : F = U.powerset := by
  ext S
  refine ⟨fun hS => mem_powerset.mpr (hFU S hS), fun hS => ?_⟩
  rw [mem_powerset] at hS
  by_cases haS : a ∈ S
  · have hE : S.erase a ∈ F := by
      have : S.erase a ∈ (U.erase a).powerset :=
        mem_powerset.mpr (erase_subset_erase a hS)
      rw [← hG] at this
      exact (mem_filter.mp this).1
    have := hF _ hE {a} ha
    rwa [union_comm, ← insert_eq, insert_erase haS] at this
  · have : S ∈ (U.erase a).powerset := mem_powerset.mpr (subset_erase.mpr ⟨hS, haS⟩)
    rw [← hG] at this
    exact (mem_filter.mp this).1

/-- A pair row with both points at most half: removing the pair keeps every
row containing it in the family. -/
theorem sdiff_pair_mem {F : Finset (Finset α)} (hF : UnionClosed F) {a b : α}
    (hp : {a, b} ∈ F) (ha : 2 * count F a ≤ F.card) (hb : 2 * count F b ≤ F.card)
    {Y : Finset α} (hY : Y ∈ F) (hpY : {a, b} ⊆ Y) : Y \ {a, b} ∈ F := by
  refine sdiff_mem hF hp ?_ hY hpY
  have hu := card_union_add_card_inter (F.filter fun X => a ∈ X) (F.filter fun X => b ∈ X)
  rw [← filter_or, ← filter_and] at hu
  have hc := card_filter_add_card_filter_not (s := F) (fun X => a ∈ X ∨ b ∈ X)
  have e1 : (F.filter fun X => ({a, b} : Finset α) ⊆ X) =
      F.filter fun X => a ∈ X ∧ b ∈ X := by
    ext X; simp [insert_subset_iff]
  have e2 : (F.filter fun X => Disjoint ({a, b} : Finset α) X) =
      F.filter fun X => ¬(a ∈ X ∨ b ∈ X) := by
    ext X; simp [disjoint_insert_left]
  rw [e1, e2]
  unfold count at ha hb
  omega

/-- A pair row can be subtracted from any row, by adjoining it first. -/
theorem sdiff_pair_mem_of_mem {F : Finset (Finset α)} (hF : UnionClosed F) {a b : α}
    (hp : {a, b} ∈ F) (hhalf : ∀ i, 2 * count F i ≤ F.card) {X : Finset α}
    (hX : X ∈ F) : X \ {a, b} ∈ F := by
  simpa only [union_sdiff_right] using
    sdiff_pair_mem hF hp (hhalf a) (hhalf b) (hF X hX _ hp) subset_union_right

/-- The two avoiding slices count each row once on average: rows avoiding
both endpoints correspond to rows containing both, even after restricting
to a predicate invariant under adjoining the pair. -/
theorem card_filter_pair_add {F : Finset (Finset α)} (hF : UnionClosed F) {a b : α}
    (hp : {a, b} ∈ F) (hhalf : ∀ i, 2 * count F i ≤ F.card)
    (q : Finset α → Prop) [DecidablePred q]
    (hq : ∀ X, q (X ∪ {a, b}) ↔ q X) :
    ((F.filter q).filter fun X => a ∉ X).card +
      ((F.filter q).filter fun X => b ∉ X).card = (F.filter q).card := by
  let G := F.filter q
  have hcard : (G.filter fun X => Disjoint {a, b} X).card =
      (G.filter fun X => ({a, b} : Finset α) ⊆ X).card := by
    refine card_bij' (fun X _ => X ∪ {a, b}) (fun X _ => X \ {a, b}) ?_ ?_ ?_ ?_
    · intro X hX
      obtain ⟨hXF, hXq⟩ := mem_filter.mp (mem_filter.mp hX).1
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hF X hXF _ hp, (hq X).mpr hXq⟩,
        subset_union_right⟩
    · intro X hX
      obtain ⟨hXG, hpX⟩ := mem_filter.mp hX
      obtain ⟨hXF, hXq⟩ := mem_filter.mp hXG
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨sdiff_pair_mem hF hp (hhalf a) (hhalf b) hXF hpX,
        (hq _).mp ?_⟩, disjoint_sdiff⟩
      rwa [sdiff_union_of_subset hpX]
    · intro X hX
      rw [union_sdiff_right, sdiff_eq_self_of_disjoint (mem_filter.mp hX).2.symm]
    · intro X hX
      exact sdiff_union_of_subset (mem_filter.mp hX).2
  have hu := card_union_add_card_inter (G.filter fun X => a ∉ X) (G.filter fun X => b ∉ X)
  rw [← filter_or, ← filter_and] at hu
  have hc := card_filter_add_card_filter_not (s := G) (fun X => a ∉ X ∨ b ∉ X)
  have hboth : (G.filter fun X => ¬(a ∉ X ∨ b ∉ X)) =
      G.filter fun X => ({a, b} : Finset α) ⊆ X := by
    ext X; simp [insert_subset_iff]
  have hneither : (G.filter fun X => a ∉ X ∧ b ∉ X) =
      G.filter fun X => Disjoint {a, b} X := by
    ext X; simp [disjoint_insert_left]
  rw [hboth] at hc
  rw [hneither] at hu
  change (G.filter fun X => a ∉ X).card + (G.filter fun X => b ∉ X).card = G.card
  omega

theorem card_filter_notMem_eq_of_pair {F : Finset (Finset α)} (hF : UnionClosed F)
    {a b : α} (hp : {a, b} ∈ F) (hhalf : ∀ i, 2 * count F i ≤ F.card) :
    2 * (F.filter fun X => b ∉ X).card = F.card := by
  have h := card_filter_pair_add hF hp hhalf (fun _ => True) (fun _ => Iff.rfl)
  simp only [filter_true] at h
  have ha := card_filter_split F a
  have hb := card_filter_split F b
  have haa := hhalf a
  have hbb := hhalf b
  omega

theorem count_filter_pair_add {F : Finset (Finset α)} (hF : UnionClosed F)
    {a b : α} (hp : {a, b} ∈ F) (hhalf : ∀ i, 2 * count F i ≤ F.card)
    {i : α} (hia : i ≠ a) (hib : i ≠ b) :
    count (F.filter fun X => a ∉ X) i + count (F.filter fun X => b ∉ X) i =
      count F i := by
  have h := card_filter_pair_add hF hp hhalf (fun X => i ∈ X) (fun X => by simp [hia, hib])
  simpa only [count, filter_filter, and_comm] using h

/-- Deleting the b-containing rows preserves the half bound on a. -/
theorem half_filter_notMem_pair_left {F : Finset (Finset α)} (hF : UnionClosed F)
    {a b : α} (hp : {a, b} ∈ F) (hhalf : ∀ i, 2 * count F i ≤ F.card) :
    2 * count (F.filter fun X => b ∉ X) a ≤ (F.filter fun X => b ∉ X).card := by
  let G := F.filter fun X => b ∉ X
  change 2 * count G a ≤ G.card
  have hsplit := card_filter_split G a
  suffices count G a ≤ (G.filter fun X => a ∉ X).card by omega
  refine card_le_card_of_injOn (fun X => X.erase a) ?_ ?_
  · intro X hX
    change X ∈ G.filter (fun Y => a ∈ Y) at hX
    obtain ⟨hXG, _⟩ := mem_filter.mp hX
    obtain ⟨hXF, hbX⟩ := mem_filter.mp hXG
    have hdiff := sdiff_pair_mem_of_mem hF hp hhalf hXF
    have he : X \ {a, b} = X.erase a := by
      ext i
      by_cases hi : i = b
      · subst i; simp [hbX]
      · simp [hi, and_comm]
    rw [he] at hdiff
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hdiff, fun hb => hbX (mem_of_mem_erase hb)⟩,
      notMem_erase a X⟩
  · intro X hX Y hY h
    change X ∈ G.filter (fun Z => a ∈ Z) at hX
    change Y ∈ G.filter (fun Z => a ∈ Z) at hY
    simpa only [insert_erase (mem_filter.mp hX).2, insert_erase (mem_filter.mp hY).2]
      using congrArg (insert a) h

/-- An avoiding slice inherits the half bound if no outside point occurs
more often there than in the other avoiding slice. -/
theorem half_filter_notMem_of_pair_le {F : Finset (Finset α)} (hF : UnionClosed F)
    {a b : α} (hp : {a, b} ∈ F) (hhalf : ∀ i, 2 * count F i ≤ F.card)
    (hcompare : ∀ i, i ≠ a → i ≠ b →
      count (F.filter fun X => b ∉ X) i ≤ count (F.filter fun X => a ∉ X) i) :
    ∀ i, 2 * count (F.filter fun X => b ∉ X) i ≤ (F.filter fun X => b ∉ X).card := by
  intro i
  by_cases hia : i = a
  · subst i
    exact half_filter_notMem_pair_left hF hp hhalf
  by_cases hib : i = b
  · subst i
    simp [count, filter_filter]
  have hc := count_filter_pair_add hF hp hhalf hia hib
  have hg := card_filter_notMem_eq_of_pair hF hp hhalf
  have hi := hhalf i
  have hle := hcompare i hia hib
  omega

def SeparatesOn (F : Finset (Finset α)) (U : Finset α) : Prop :=
  ∀ i ∈ U, ∀ j ∈ U, i ≠ j → ∃ X ∈ F, ¬ (i ∈ X ↔ j ∈ X)

/-- A separating pair leaves full support and separation after deleting
the rows containing one endpoint. -/
theorem full_separating_filter_notMem_of_pair {F : Finset (Finset α)} {U : Finset α}
    (hF : UnionClosed F) (hU : U ∈ F) (hFU : ∀ X ∈ F, X ⊆ U)
    (hsep : SeparatesOn F U) {a b : α} (hab : a ≠ b) (hp : {a, b} ∈ F)
    (hhalf : ∀ i, 2 * count F i ≤ F.card) :
    (U.erase b ∈ F.filter fun X => b ∉ X) ∧
      (∀ X ∈ (F.filter fun X => b ∉ X), X ⊆ U.erase b) ∧
      SeparatesOn (F.filter fun X => b ∉ X) (U.erase b) := by
  let G := F.filter fun X => b ∉ X
  let H := F.filter fun X => a ∉ X
  have ha : a ∈ U := hFU _ hp (by simp)
  have hb : b ∈ U := hFU _ hp (by simp)
  have hp' : {b, a} ∈ F := by simpa only [pair_comm] using hp
  have hcardG := card_filter_notMem_eq_of_pair hF hp hhalf
  have hcardH := card_filter_notMem_eq_of_pair hF hp' hhalf
  have hcard : G.card = H.card := by
    change 2 * G.card = F.card at hcardG
    change 2 * H.card = F.card at hcardH
    omega
  have hmixed : ∃ X ∈ G, a ∈ X := by
    by_contra! h
    have hsub : G ⊆ H := fun X hX => mem_filter.mpr ⟨(mem_filter.mp hX).1, h X hX⟩
    have heq := eq_of_subset_of_card_le hsub hcard.ge
    obtain ⟨X, hXF, hXsep⟩ := hsep a ha b hb hab
    apply hXsep
    have hnot : a ∉ X ↔ b ∉ X := by
      simpa [G, H, hXF] using (Finset.ext_iff.mp heq X).symm
    tauto
  have htrace (X : Finset α) (hX : X ∈ F) : X \ {a, b} ∈ G := by
    exact mem_filter.mpr ⟨sdiff_pair_mem_of_mem hF hp hhalf hX, by simp⟩
  have hsub (X : Finset α) (hX : X ∈ G) : X ⊆ U.erase b :=
    subset_erase.mpr ⟨hFU X (mem_filter.mp hX).1, (mem_filter.mp hX).2⟩
  have htop : U.erase b ∈ G := by
    obtain ⟨X, hX, haX⟩ := hmixed
    obtain ⟨hXF, hbX⟩ := mem_filter.mp hX
    obtain ⟨hUF, hbU⟩ := mem_filter.mp (htrace U hU)
    have heq : X ∪ (U \ {a, b}) = U.erase b := by
      ext i
      by_cases hia : i = a
      · subst i; simp [hab, haX, ha]
      by_cases hib : i = b
      · subst i; simp [hbX]
      · simpa [hia, hib] using (or_iff_right_of_imp (fun hi : i ∈ X => hFU X hXF hi))
    rw [← heq]
    exact mem_filter.mpr ⟨hF X hXF _ hUF, by simp [hbX, hbU]⟩
  refine ⟨htop, hsub, ?_⟩
  intro i hi j hj hij
  obtain ⟨hib, hiU⟩ := mem_erase.mp hi
  obtain ⟨hjb, hjU⟩ := mem_erase.mp hj
  by_cases hia : i = a
  · subst i
    exact ⟨_, htrace U hU, by simp [hij.symm, hjb, hjU]⟩
  by_cases hja : j = a
  · subst j
    exact ⟨_, htrace U hU, by simp [hij, hib, hiU]⟩
  obtain ⟨X, hX, hXsep⟩ := hsep i hiU j hjU hij
  exact ⟨_, htrace X hX, by simpa [hia, hib, hja, hjb] using hXsep⟩

/-- Once the avoiding slice is a power set, the original pair yields
both singleton endpoints, and the singleton splitting lemma lifts it. -/
theorem eq_powerset_of_pair_filter {F : Finset (Finset α)} {U : Finset α}
    (hF : UnionClosed F) (hFU : ∀ X ∈ F, X ⊆ U) {a b : α}
    (hab : a ≠ b) (hp : {a, b} ∈ F) (hhalf : ∀ i, 2 * count F i ≤ F.card)
    (hG : (F.filter fun X => b ∉ X) = (U.erase b).powerset) : F = U.powerset := by
  have haU : a ∈ U := hFU _ hp (by simp)
  have haG : {a} ∈ F.filter fun X => b ∉ X := by
    rw [hG, mem_powerset, singleton_subset_iff]
    exact mem_erase.mpr ⟨hab, haU⟩
  have hbF := erase_mem_of_singleton hF (mem_filter.mp haG).1 (hhalf a) hp (by simp)
  have hbare : ({a, b} : Finset α).erase a = {b} := erase_insert (by simpa using hab)
  rw [hbare] at hbF
  exact eq_powerset hF hbF hFU hG

/-- To use rigidity on one fewer point, it suffices that the slice avoiding
one endpoint of a separating pair row is at most half. -/
theorem eq_powerset_of_pair_induction {F : Finset (Finset α)} {U : Finset α}
    (hF : UnionClosed F) (hU : U ∈ F) (hFU : ∀ X ∈ F, X ⊆ U)
    (hsep : SeparatesOn F U) {a b : α} (hab : a ≠ b) (hp : {a, b} ∈ F)
    (hhalf : ∀ i, 2 * count F i ≤ F.card)
    (hslice : ∀ i, 2 * count (F.filter fun X => b ∉ X) i ≤ (F.filter fun X => b ∉ X).card)
    (ih : ∀ G : Finset (Finset α), UnionClosed G → U.erase b ∈ G →
      (∀ X ∈ G, X ⊆ U.erase b) → SeparatesOn G (U.erase b) →
      (∀ i, 2 * count G i ≤ G.card) → G = (U.erase b).powerset) :
    F = U.powerset := by
  obtain ⟨htop, hsub, hsep'⟩ := full_separating_filter_notMem_of_pair hF hU hFU hsep hab hp hhalf
  exact eq_powerset_of_pair_filter hF hFU hab hp hhalf
    (ih _ (unionClosed_filter_notMem hF b) htop hsub hsep' hslice)

/-- If the avoiding slice fails the half bound, a point outside the pair
is over half there and strictly under half in the other avoiding slice. -/
theorem exists_crossed_count_of_pair {F : Finset (Finset α)} (hF : UnionClosed F)
    {a b : α} (hp : {a, b} ∈ F) (hhalf : ∀ i, 2 * count F i ≤ F.card)
    (hbad : ¬ ∀ i, 2 * count (F.filter fun X => b ∉ X) i ≤ (F.filter fun X => b ∉ X).card) :
    ∃ i, i ≠ a ∧ i ≠ b ∧
      (F.filter fun X => b ∉ X).card < 2 * count (F.filter fun X => b ∉ X) i ∧
      2 * count (F.filter fun X => a ∉ X) i < (F.filter fun X => a ∉ X).card := by
  push Not at hbad
  obtain ⟨i, hi⟩ := hbad
  have hia : i ≠ a := by
    rintro rfl
    exact (not_lt_of_ge (half_filter_notMem_pair_left hF hp hhalf)) hi
  have hib : i ≠ b := by
    rintro rfl
    simp [count, filter_filter] at hi
  have hp' : {b, a} ∈ F := by simpa only [pair_comm] using hp
  have hGa := card_filter_notMem_eq_of_pair hF hp' hhalf
  have hGb := card_filter_notMem_eq_of_pair hF hp hhalf
  have hc := count_filter_pair_add hF hp hhalf hia hib
  have hhalf_i := hhalf i
  exact ⟨i, hia, hib, hi, by omega⟩

/-- If singleton and pair rows cover the support of a separating family,
the family is a power set. -/
theorem eq_powerset_of_small_row_cover {F : Finset (Finset α)} {U : Finset α}
    (hF : UnionClosed F) (hU : U ∈ F) (hFU : ∀ X ∈ F, X ⊆ U)
    (hsep : SeparatesOn F U) (hhalf : ∀ i, 2 * count F i ≤ F.card)
    (hcover : ∀ i ∈ U, {i} ∈ F ∨ ∃ j, j ≠ i ∧ {i, j} ∈ F) :
    F = U.powerset := by
  have hsingle (a : α) (ha : a ∈ U) : {a} ∈ F := by
    by_contra hna
    obtain ⟨b, hba, hp⟩ := (hcover a ha).resolve_left hna
    have hab := hba.symm
    have hnb : {b} ∉ F := by
      intro hbs
      apply hna
      have h := erase_mem_of_singleton hF hbs (hhalf b) hp (by simp)
      rw [pair_comm a b, erase_insert (by simpa using hba)] at h
      exact h
    have hb : b ∈ U := hFU _ hp (by simp)
    have hthird {x y c : α} (hyx : y ≠ x) (hyc : y ≠ c)
        (hxy : {x, y} ∈ F) (hxc : {x, c} ∈ F) : {y} ∈ F := by
      have h := sdiff_pair_mem_of_mem hF hxc hhalf hxy
      have he : ({x, y} : Finset α) \ {x, c} = {y} := by
        ext i
        simp only [mem_sdiff, mem_insert, mem_singleton]
        grind
      rwa [he] at h
    let W := F.filter fun X => ¬ (a ∈ X ↔ b ∈ X)
    obtain ⟨Y, hY, hYsep⟩ := hsep a ha b hb hab
    obtain ⟨X, hX, hmin⟩ := exists_min_image W card ⟨Y, mem_filter.mpr ⟨hY, hYsep⟩⟩
    obtain ⟨hXF, hXsep⟩ := mem_filter.mp hX
    obtain ⟨c, hcX, hca, hcb⟩ : ∃ c ∈ X, c ≠ a ∧ c ≠ b := by
      by_contra! h
      by_cases haX : a ∈ X
      · apply hna
        convert hXF using 1
        ext i
        simp only [mem_singleton]
        grind
      · apply hnb
        convert hXF using 1
        ext i
        simp only [mem_singleton]
        grind
    have hshort {p : Finset α} (hc : c ∈ p) (hap : a ∉ p) (hbp : b ∉ p)
        (hmem : X \ p ∈ F) : False := by
      have hW : X \ p ∈ W := mem_filter.mpr ⟨hmem, by simpa [hap, hbp] using hXsep⟩
      have hlt : X \ p ⊂ X := Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun he =>
        (mem_sdiff.mp (he.symm ▸ hcX)).2 hc⟩
      exact (not_lt_of_ge (hmin _ hW)) (card_lt_card hlt)
    rcases hcover c (hFU X hXF hcX) with hcs | ⟨d, _, hcd⟩
    · apply hshort (p := {c}) (by simp) (by simp [hca.symm]) (by simp [hcb.symm])
      rw [sdiff_singleton_eq_erase]
      exact erase_mem_of_singleton hF hcs (hhalf c) hXF hcX
    · have hda : d ≠ a := by
        rintro rfl
        apply hnb
        exact hthird hba hcb.symm hp (by simpa only [pair_comm] using hcd)
      have hdb : d ≠ b := by
        rintro rfl
        apply hna
        exact hthird hab hca.symm (by simpa only [pair_comm] using hp)
          (by simpa only [pair_comm] using hcd)
      exact hshort (p := {c, d}) (by simp) (by simp [hca.symm, hda.symm])
        (by simp [hcb.symm, hdb.symm]) (sdiff_pair_mem_of_mem hF hcd hhalf hXF)
  have hempty : ∅ ∈ F := by
    by_cases h : U.Nonempty
    · obtain ⟨a, ha⟩ := h
      simpa using erase_mem_of_singleton hF (hsingle a ha) (hhalf a) (hsingle a ha) (by simp)
    · rwa [not_nonempty_iff_eq_empty.mp h] at hU
  have hall (S : Finset α) : S ⊆ U → S ∈ F := by
    induction S using Finset.induction_on with
    | empty => exact fun _ => hempty
    | @insert i S hi ih =>
      intro hS
      have ⟨hiU, hSU⟩ := insert_subset_iff.mp hS
      rw [insert_eq, union_comm]
      exact hF S (ih hSU) {i} (hsingle i hiU)
  ext S
  exact ⟨fun hS => mem_powerset.mpr (hFU S hS), fun hS => hall S (mem_powerset.mp hS)⟩

end Frankl.SmallRows
