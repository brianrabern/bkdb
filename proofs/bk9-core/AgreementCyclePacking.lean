import AgreementUniform
import MixedLists

/-! Leave one low component for a repetition. All other components
can be served by triples, even if one endpoint is a precolored low. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R W D A : Finset V} {x y z i u v : V} {c : V → ℕ}

open Static Requests
variable {T : Finset V}

theorem Least.withCycles (h : Least G S) (low : T ⊆ lowPart G 4 S)
    (cl : Clustered G (S \ T)) (d : Component G T D)
    (reg : ∀ C, Component G T C → C ≠ D → ∀ j ∈ C, degIn G C j = 2)
    (cap : ∀ j ∈ S \ T, degIn G (T \ D) j ≤ 2)
    (m : i ∈ D) (a : x ∈ anchors G (S \ T) i) (b : y ∈ anchors G (S \ T) i)
    (sep : ¬Reach G (S \ T) x y) (one : degIn G (T \ D) y ≤ 1) : False := by
  let W := S \ T
  let left := fun j => W.filter (Reach G W j)
  have self {j} (n : j ∈ W) : j ∈ left j := mem_filter.mpr ⟨n,.refl⟩
  have many (Q : Finset V) : edgeDegree W left Q ≤ 4 := by
    let M := W.filter (fun j => left j = Q)
    have reach {j k} (l : j ∈ M) (r : k ∈ M) : Reach G W j k := by
      have t := self (mem_filter.mp r).1
      rw [(mem_filter.mp r).2,← (mem_filter.mp l).2] at t
      exact (mem_filter.mp t).2
    by_contra! big
    obtain ⟨B,s,k⟩ := exists_subset_card_eq (show 5 ≤ M.card from big)
    exact h.noFive (s.trans ((filter_subset ..).trans sdiff_subset)) k
      (fun _ u _ v => cl _ (mem_filter.mp (s u)).1 _ (mem_filter.mp (s v)).1 (reach (s u) (s v)))
  let R := {C // Component G T C ∧ C ≠ D}
  let rows (r : R) := r.val
  have inside (r : R) : rows r ⊆ T \ D := fun _ n =>
    mem_sdiff.mpr ⟨r.property.1.sub n,fun l => r.property.2 (r.property.1.unique d n l)⟩
  have dis : Pairwise fun j k => Disjoint (rows j) (rows k) :=
    fun j k ne => disjoint_left.mpr fun _ l r =>
      ne (Subtype.ext (j.property.1.unique k.property.1 l r))
  have supply (r : R) : 6 ≤ crossing G W (rows r) :=
    r.property.1.supply low (reg _ r.property.1 r.property.2)
  have apart : left x ≠ left y := by
    intro eq
    have k := self (mem_anchors.mp b).1
    rw [← eq] at k
    exact sep (mem_filter.mp k).2
  obtain ⟨f,bd,inj,eq,tr⟩ := equal_triples left many inside dis cap supply
    (mem_anchors.mp a).1 (mem_anchors.mp b).1 apart one
  have col : FourOn G W f := by
    refine ⟨bd,?_⟩
    intro j l k r e g
    have path : Reach G W j k := .single ⟨e,r⟩
    refine e.ne (inj _ l _ r ?_ g)
    ext t
    simp only [left,mem_filter]
    exact and_congr_right fun _ =>
      ⟨fun p => (Reach.symm path l).trans p,fun p => path.trans p⟩
  apply h.crit.bad
  apply extend_mixed low col
  intro C q
  by_cases l : C = D
  · subst C
    exact .inl ⟨_,m,fun good => sep (by rw [good a b eq])⟩
  exact .inr ⟨reg _ q l,tr ⟨C,q,l⟩⟩


/-- No vertex outside *any* four-clique has three neighbors in it. -/
theorem Least.threeOfFour (h : Least G S) (sub : A ⊆ S) (cl : CliqueOn G A)
    (size : A.card = 4) (m : i ∈ S) (out : i ∉ A) : degIn G A i ≤ 2 := by
  by_contra! big
  obtain ⟨B,s,k⟩ := exists_subset_card_eq (show 3 ≤ #(anchors G A i) from big)
  have ba := s.trans (show anchors G A i ⊆ A from filter_subset ..)
  obtain ⟨j,n,o⟩ := exists_mem_notMem_of_card_lt_card (show B.card < A.card by omega)
  have diff : i ≠ j := fun e => out (e.symm ▸ n)
  have hit (v) (l : v ∈ B) := (mem_anchors.mp (s l)).2
  by_cases e : G.Adj i j
  · have eq : insert j B = A := eq_of_subset_of_card_le (insert_subset n ba)
      (by rw [card_insert_of_notMem o,k,size])
    apply h.noFive (insert_subset m sub) (by rw [card_insert_of_notMem out,size])
    apply extend_clique cl
    intro v r
    rw [← eq,mem_insert] at r
    exact r.elim (fun f => f.symm ▸ e) (hit v)
  exact h.noOverlap ⟨ba.trans sub,k,m,sub n,diff,e,hit,
    fun _ l => cl _ n _ (ba l) (by rintro rfl; contradiction)⟩
    (clique_two_conn (fun _ l _ r => cl _ (ba l) _ (ba r))).1

/-- Put a pure leaf on the exterior with its three high neighbors.
If its successor has at most one remaining low neighbor, it can
request a repetition with the leaf while all cycles get triples. -/
theorem Least.endWithCycles (h : Least G S) (low : T ⊆ lowPart G 4 S)
    (cl : Clustered G (S \ T)) (d : Component G T D)
    (reg : ∀ C, Component G T C → C ≠ D → ∀ j ∈ C, degIn G C j = 2)
    (cap : ∀ j ∈ S \ T, degIn G (T \ D) j ≤ 2)
    (m : i ∈ D) (thin : degIn G D i ≤ 1) (b : y ∈ anchors G (S \ T) i)
    (full : degIn G (S \ T) y = 3) (one : degIn G (T \ D) y ≤ 1) : False := by
  let W := S \ T
  let A := insert y (anchors G W y)
  have ym := (mem_anchors.mp b).1
  have aw : A ⊆ W := insert_subset ym (filter_subset ..)
  have path (j) (n : j ∈ A) : Reach G W y j := by
    rcases mem_insert.mp n with rfl|l
    · exact .refl
    exact .single ⟨(mem_anchors.mp l).2,aw n⟩
  have ck : CliqueOn G A := fun j n k l =>
    cl _ (aw n) _ (aw l) ((Reach.symm (path _ n) ym).trans (path _ l))
  have sz : A.card = 4 := by
    have o : y ∉ anchors G W y := fun r => (mem_anchors.mp r).2.ne rfl
    rw [show A = insert y (anchors G W y) from rfl,card_insert_of_notMem o]
    exact congrArg Nat.succ full
  have lm := mem_filter.mp (low (d.sub m))
  have bound := h.threeOfFour (aw.trans sdiff_subset) ck sz lm.1
    (fun k => (mem_sdiff.mp (aw k)).2 (d.sub m))
  have sum := degIn_union (G := G) (disjoint_sdiff (s := T) (t := S)) i
  rw [union_sdiff_of_subset (low.trans (filter_subset ..)),lm.2,← d.degree m] at sum
  obtain ⟨x,r,s⟩ := exists_mem_notMem_of_card_lt_card
    (show #(anchors G A i) < #(anchors G (S \ T) i) by unfold degIn at *; omega)
  apply h.withCycles low cl d reg cap m r b _ one
  intro xy
  apply s
  refine mem_anchors.mpr ⟨mem_insert.mpr (or_iff_not_imp_left.mpr fun ne => ?_),(mem_anchors.mp r).2⟩
  exact mem_anchors.mpr ⟨(mem_anchors.mp r).1,(cl _ (mem_anchors.mp r).1 _ ym xy ne).symm⟩

end BK9.V3.Agreement
