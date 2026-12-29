import TightFour
import OddContacts

/-! # A colouring criterion allowing arbitrary cycles and high fours -/
namespace ThreeEdges.Rotate
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest
open ThreeEdges.Fours ThreeEdges.Cut ThreeEdges.Bits
open scoped Classical
variable {V I : Type} [DecidableEq I] [DecidableEq V] {H D : Finset V}
    {b : V → I} {c : V → Ink}

theorem automatic (inc : D ⊆ H) (ok : Proper H b c)
    (i : I) (big : D.card < 2 * (slice b D i).card) : OddAt D c := by
  let K := slice b D i
  have sub : K ⊆ D := filter_subset ..
  have inj : Set.InjOn c ↑K := by
    intro x a y h e
    by_contra n
    exact ok _ (inc (sub a)) _ (inc (sub h))
      ((mem_filter.mp a).2.trans (mem_filter.mp h).2.symm) n e
  change D.card < 2 * K.card at big
  have ex : ∃ y ∈ K, c y ∉ (D \ K).image c := by
    by_contra! h
    have l : K.image c ⊆ (D \ K).image c := image_subset_iff.mpr h
    have q := (card_le_card l).trans card_image_le
    rw [card_image_iff.mpr inj,card_sdiff_of_subset sub] at q
    have := card_le_card sub
    omega
  obtain ⟨y,m,n⟩ := ex
  have f : (D.filter fun z => c z = c y) = {y} := by
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨mem_filter.mpr ⟨sub m,rfl⟩,fun z a => ?_⟩
    obtain ⟨p,q⟩ := mem_filter.mp a
    by_cases k : z ∈ K
    · exact inj k m q
    exact (n (mem_image.mpr ⟨z,mem_sdiff.mpr ⟨p,k⟩,q⟩)).elim
  exact ⟨c y,by rw [f,card_singleton]; decide⟩

def BalancedRow [Fintype I] (b : V → I) (D : Finset V) :=
  (∃ i, D.card < 2 * (slice b D i).card) ∨
  2 * singleCount b D < oddCount b D ∨
  (2 * singleCount b D = oddCount b D ∧ OnePair b D)

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {S L : Finset V}

theorem two_uses (ls : L ⊆ S) (cap : ∀ x ∈ S, degIn G S x ≤ 5)
    (R : Rest G S L → Finset V) (pick : ∀ d, Pick G (S \ L) d.val.val (R d)) :
    TwoUses (S \ L) (box G (S \ L)) R := by
  classical
  intro i big x m
  let K := slice (box G (S \ L)) (S \ L) i
  have cl : CliqueOn G K := fun y a z k =>
    adj_of_box ((mem_filter.mp a).2.trans (mem_filter.mp k).2.symm)
  have two : degIn G L x ≤ 2 := by
    have p := (mem_filter.mp m).1
    have k := cap x (mem_sdiff.mp p).1
    have l := cl.degIn_add_one m
    have e := degIn_union (G := G) (disjoint_sdiff (s := L) (t := S)) x
    rw [union_sdiff_of_subset ls] at e
    have d := degIn_mono (G := G) (show K ⊆ S \ L from filter_subset ..) x
    change 4 ≤ K.card at big
    omega
  let A := univ.filter fun j => x ∈ R j
  let r : Rest G S L → Row G L := Subtype.val
  have pos (j) (a : j ∈ A) : 1 ≤ degIn G (r j).val x := by
    obtain ⟨B,u,_,v,p,w,q,e⟩ := pick j
    have l := (mem_filter.mp a).2
    rw [e] at l
    rcases mem_union.mp l with h|h
    · exact degIn_pos_iff.mpr ⟨v,u (mem_filter.mp p).1,(mem_anchors.mp (mem_sdiff.mp h).1).2.symm⟩
    exact degIn_pos_iff.mpr ⟨w,u (mem_filter.mp q).1,(mem_anchors.mp (mem_sdiff.mp h).1).2.symm⟩
  have t : ∑ j ∈ A, degIn G (r j).val x ≤ 2 := calc
    _ = ∑ j ∈ A.image r, degIn G j.val x := (sum_image Subtype.val_injective.injOn).symm
    _ ≤ _ := (sum_le_sum_of_subset (subset_univ _)).trans ((contact_sum x).trans two)
  simpa [A] using (sum_le_sum pos).trans t

theorem balanced_rows (ls : L ⊆ lo G S) (cap : ∀ x ∈ S, degIn G S x ≤ 5)
    (cl : Cluster G (S \ L)) (col : ColOn G (S \ L) 4)
    (R : Rest G S L → Finset V)
    (pick : ∀ d, Pick G (S \ L) d.val.val (R d))
    (rows : ∀ d, BalancedRow (box G (S \ L)) (R d)) : ColOn G S 4 := by
  classical
  let b := box G (S \ L)
  let T := Planned G S L
  choose U h using (fun t : T => plan_demand ls t.val.property t.property)
  have sub (t) : U t ⊆ S \ L := (h t).1.trans (filter_subset ..)
  have pairs (t) (i) : touches b U i t → (slice b (U t) i).card = 2 := (h t).2.2.1 i
  have cost := combined (ls.trans low_sub) cap U h R pick
  have start : ∃ c, Fit (S \ L) b U c :=
    efficient (ready col) sub (fun t => (h t).2.1) pairs (fun i => by
      have k := cost i
      unfold loadAt at k
      unfold b
      omega)
  let D := univ.filter fun j => ¬(∃ i, (R j).card < 2 * (slice b (R j) i).card)
  have good (j) (m : j ∈ D) := (rows j).resolve_left (mem_filter.mp m).2
  obtain ⟨c,fit,ok⟩ := balanced start sub pairs (fun j => pick_sub (pick j)) cost
    (two_uses (ls.trans low_sub) cap R pick) D
    (fun j m => (good j m).elim le_of_lt (fun e => e.1.le))
    (fun j m eq => ((good j m).resolve_left eq.not_lt).2)
  apply extend_picks ls cl R pick U h c fit.1 fit.2.2
  intro j
  by_cases m : j ∈ D
  · exact odd_of_sum (ok j m)
  obtain ⟨i,p⟩ := not_not.mp (fun n => m (mem_filter.mpr ⟨mem_univ _,n⟩))
  exact automatic (pick_sub (pick j)) fit.1 i p

end ThreeEdges.Rotate
