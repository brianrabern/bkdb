import TriPairs

/-! Local elimination with two resources: contacts and ports used twice. -/
namespace Reopen.Door.Clear.Tri.Signed
open SimpleGraph Finset Function BK9 BK9.GallaiForest
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U A B : Finset V} {x y z u v i j k r : V} {L : V → Finset ℕ} {w : V → ℤ}

open LowEdge
variable {D E S : Finset V} {f g h : V → ℕ} {a b c d w : V}

variable {J : Finset (Finset V)}

noncomputable def twice (G : SimpleGraph V) [DecidableRel G.Adj] (U Q : Finset V) :=
  Q.filter fun a => 2 ≤ degIn G U a

noncomputable def credit (G : SimpleGraph V) [DecidableRel G.Adj] (U Q : Finset V) :=
  (∑ x ∈ U, degIn G Q x) + 2 * #(twice G U Q)

theorem fifteen (sub : J ⊆ pieces G) (T : Triple G Q) :
    (∑ U ∈ J, credit G U Q) ≤ 15 := by
  have dis : (↑J : Set (Finset V)).PairwiseDisjoint (fun U => twice G U Q) := by
    intro A i B j ne
    apply Finset.disjoint_left.mpr
    intro a u v
    have k := portBound T (Y := A ∪ B) (fun _ l =>
      (mem_union.mp l).elim (pieceLow (sub i)) (pieceLow (sub j))) _ (mem_filter.mp u).1
    rw [degIn_union (show Disjoint A B from piecesDisjoint sub i j ne)] at k
    have := (mem_filter.mp u).2
    have := (mem_filter.mp v).2
    omega
  have b := ninePerTriangle sub T
  rw [sum_biUnion (piecesDisjoint sub)] at b
  have a : J.biUnion (fun U => twice G U Q) ⊆ Q := by
    intro y m
    obtain ⟨_,_,l⟩ := mem_biUnion.mp m
    exact (mem_filter.mp l).1
  have h := card_le_card a
  rw [card_biUnion dis,T.size] at h
  unfold credit
  rw [sum_add_distrib,← mul_sum]
  simpa only [id] using (show (∑ U ∈ J, ∑ x ∈ id U, degIn G Q x) +
    2 * ∑ U ∈ J, #(twice G U Q) ≤ 15 by omega)

structure Request (V : Type) where
  accept : (V → ℕ) → Prop
  usesQ : Finset V → Prop

noncomputable def Request.loss (P : Request V) (Q : Finset V) (f : V → ℕ) :=
  if P.usesQ Q then (six Q).filter fun g => ¬P.accept (switch Q f g) else ∅

def saving (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (P : Request V)
    (Q : Finset V) (k : ℕ) :=
  ∀ f, Fits G six f → 2 * #(P.loss Q f) + k ≤ credit G U Q

def exitAt (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (P : Request V) :=
  ∃ Q, Triple G Q ∧ P.usesQ Q ∧ saving G U P Q 4

structure Valid (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (P : Request V) : Prop where
  extend : ∀ f, Fits G six f → P.accept f → ListCol G U (lists G f)
  stable : ∀ Q, Triple G Q → ¬P.usesQ Q → ∀ f, Fits G six f → P.accept f →
    ∀ g ∈ six Q, P.accept (switch Q f g)
  pay : ∀ Q, Triple G Q → saving G U P Q 0

def Rooted (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (P : Request V) :=
  ∃ x, Backed G U x ∧ ∀ f, Fits G six f →
    ¬Set.InjOn f ↑(anchors G (highs G) x) → P.accept f

def Mixed (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :=
  ∃ P, Valid G U P ∧ (exitAt G U P ∨ Rooted G U P)

variable {P : Finset V → Request V}

theorem peelRequests (sub : J ⊆ pieces G) (ok : ∀ U ∈ J, Valid G U (P U))
    (base : ∀ I ⊆ J, (∀ U ∈ I, ¬exitAt G U (P U)) →
      ∃ f, Fits G six f ∧ ∀ U ∈ I, (P U).accept f) :
    ∃ f, Fits G six f ∧ ∀ U ∈ J, (P U).accept f := by
  induction J using Finset.strongInduction with
  | H J ih =>
    by_cases n : ∀ U ∈ J, ¬exitAt G U (P U)
    · exact base J (Subset.refl _) n
    push Not at n
    obtain ⟨A,m,Q,T,l,b⟩ := n
    let D := J.filter fun U => ¬(P U).usesQ Q
    have s : D ⊂ J := ⟨filter_subset ..,fun k => (mem_filter.mp (k m)).2 l⟩
    obtain ⟨f,F,a⟩ := ih D s (s.1.trans sub) (fun _ h => ok _ (s.1 h))
      (fun _ k => base _ (k.trans s.1))
    let R := fun U => (P U).loss Q f
    have pay (U) (i : U ∈ J) : 2 * #(R U) + (if U = A then 4 else 0) ≤ credit G U Q := by
      split
      next e => subst U; exact b f F
      exact (ok _ i).pay Q T _ F
    have h := (sum_le_sum pay).trans (fifteen sub T)
    rw [sum_add_distrib,← mul_sum,sum_ite_eq' _ A,ite_eq_left m] at h
    obtain ⟨g,t,d⟩ := exists_mem_notMem_of_card_lt_card
      (show #(J.biUnion R) < #(six Q) by
        rw [sixSize T.size]; exact card_biUnion_le.trans_lt (by omega))
    refine ⟨_,F.change T t,fun U i => ?_⟩
    by_cases q : (P U).usesQ Q
    · by_contra no
      exact d (mem_biUnion.mpr ⟨U,i,by simpa [R,Request.loss,q,t] using no⟩)
    exact (ok _ i).stable Q T q f F (a _ (mem_filter.mpr ⟨i,q⟩)) g t

theorem mixedColor (cov : ∀ x, G.degree x = 5 → ∃ Q, x ∈ Q ∧ Triple G Q)
    (ky : DensityFour G) (mix : ∀ U ∈ pieces G, Possible G U → Mixed G U) :
    G.Colorable 4 := by
  let J := (pieces G).filter (Possible G)
  have sub : J ⊆ pieces G := filter_subset ..
  have pick U : ∃ P, U ∈ J → Valid G U P ∧ (exitAt G U P ∨ Rooted G U P) := by
    by_cases m : U ∈ J
    · obtain ⟨P,h⟩ := mix U (sub m) (mem_filter.mp m).2
      exact ⟨P,fun _ => h⟩
    exact ⟨⟨fun _ => True,fun _ => False⟩,fun r => (m r).elim⟩
  choose P h using pick
  have base (I) (s : I ⊆ J) (n : ∀ U ∈ I, ¬exitAt G U (P U)) :
      ∃ f, Fits G six f ∧ ∀ U ∈ I, (P U).accept f := by
    obtain ⟨f,F,t⟩ := backedFamily cov ky (s.trans sub)
      (fun U x => ∀ g, Fits G six g → ¬Set.InjOn g ↑(anchors G (highs G) x) → (P U).accept g)
      (fun U l => (h _ (s l)).2.resolve_left (n _ l))
    refine ⟨f,F,fun U m => ?_⟩
    obtain ⟨_,p,a⟩ := t _ m
    exact p _ F a
  obtain ⟨f,F,a⟩ := peelRequests sub (fun _ l => (h _ l).1) base
  apply finish ((fullMenu cov).paint F)
  intro U m
  by_contra n
  have j : U ∈ J := mem_filter.mpr ⟨m,f,F,n⟩
  exact n ((h _ j).1.extend f F (a U j))

theorem actualMixed (U : Finset V)
    (pay : ∀ Q ∈ near G U, ∀ f, Fits G six f →
      2 * #(rejects G U Q f) ≤ credit G U Q)
    (save : ∃ Q ∈ near G U, ∀ f, Fits G six f →
      2 * #(rejects G U Q f) + 4 ≤ credit G U Q) :
    Mixed G U := by
  let P : Request V := ⟨fun f => ListCol G U (lists G f),fun Q => Q ∈ near G U⟩
  have eq (Q) (i : Q ∈ near G U) (f) : P.loss Q f = rejects G U Q f := by
    simp [P,Request.loss,i,rejects]
  obtain ⟨A,m,k⟩ := save
  refine ⟨P,⟨fun _ _ h => h,?_,?_⟩,.inl ⟨A,(mem_filter.mp m).2.1,m,?_⟩⟩
  · rintro Q T n f _ ⟨h,l,v⟩ g _
    refine ⟨h,fun x i => ?_,v⟩
    have e : (anchors G (highs G) x).image (switch Q f g) =
        (anchors G (highs G) x).image f := image_congr fun y t => ite_eq_right fun j =>
      n (mem_filter.mpr ⟨mem_univ _,T,x,i,y,j,(mem_anchors.mp t).2⟩)
    unfold lists
    rw [e]
    exact l _ i
  · intro Q _ f F
    by_cases i : Q ∈ near G U
    · rw [eq _ i,add_zero]; exact pay Q i f F
    simp [P,Request.loss,i]
  intro f F
  rw [eq _ m]
  exact k f F

end Reopen.Door.Clear.Tri.Signed
