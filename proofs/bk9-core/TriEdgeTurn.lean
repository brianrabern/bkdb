import TriEdgeRow

/-! The average number of contacts per incident low edge is at least three
somewhere, so one local table step always applies. -/
namespace Reopen.Door.Clear.Tri.Signed
open SimpleGraph Finset Function BK9 BK9.GallaiForest
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U A B : Finset V} {x y z u v i j k r : V} {L : V → Finset ℕ} {w : V → ℤ}

open LowEdge
variable {D E S : Finset V} {f g h : V → ℕ} {a b c d w : V}

open Masks
variable {J I : Finset (Finset V)}

noncomputable def touches (G : SimpleGraph V) [DecidableRel G.Adj]
    (Q : Finset V) (J : Finset (Finset V)) := J.filter fun U => Q ∈ near G U

noncomputable def links (G : SimpleGraph V) [DecidableRel G.Adj] (U Q : Finset V) :=
  ∑ x ∈ U, degIn G Q x

theorem heavyTriangle (cov : ∀ x, G.degree x = 5 → ∃ Q, x ∈ Q ∧ Triple G Q)
    (ne : J.Nonempty) (b : ∀ U ∈ J, 6 ≤ boundaryCount G U)
    (s : ∀ U ∈ J, #(near G U) ≤ 2) :
    ∃ Q, Triple G Q ∧ (touches G Q J).Nonempty ∧
      3 * #(touches G Q J) ≤ ∑ U ∈ touches G Q J, links G U Q := by
  let Z := J.biUnion (near G)
  have bound (U) (i : U ∈ J) : 6 ≤ ∑ Q ∈ near G U, links G U Q := by
    apply (b U i).trans
    unfold links
    rw [sum_comm]
    refine sum_le_sum fun x l => ?_
    apply le_trans _ (card_biUnion_le (s := near G U) (t := fun Q => anchors G Q x))
    apply card_le_card
    intro y h
    obtain ⟨a,e⟩ := mem_anchors.mp h
    obtain ⟨Q,j,T⟩ := cov y (mem_filter.mp a).2
    exact mem_biUnion.mpr ⟨Q,mem_filter.mpr ⟨mem_univ _,T,x,l,y,j,e⟩,mem_anchors.mpr ⟨j,e⟩⟩
  have z : Z.Nonempty := by
    obtain ⟨U,i⟩ := ne
    have t := bound _ i
    rcases (near G U).eq_empty_or_nonempty with l|⟨Q,j⟩
    · simp [l] at t
    exact ⟨Q,mem_biUnion.mpr ⟨U,i,j⟩⟩
  have eq (U) (m : U ∈ J) : Z.filter (fun Q => Q ∈ near G U) = near G U :=
    Finset.ext fun _ => mem_filter.trans
      ⟨And.right,fun a => ⟨mem_biUnion.mpr ⟨U,m,a⟩,a⟩⟩
  by_contra! n
  have h (Q) (i : Q ∈ Z) : (∑ U ∈ touches G Q J, links G U Q) < 3 * #(touches G Q J) := by
    obtain ⟨U,l,q⟩ := mem_biUnion.mp i
    exact n _ (mem_filter.mp q).2.1 ⟨U,mem_filter.mpr ⟨l,q⟩⟩
  have k := sum_lt_sum_of_nonempty z h
  unfold touches at k
  simp only [sum_filter,card_filter,← mul_sum] at k
  rw [sum_comm,sum_comm (s := Z)] at k
  apply k.not_ge
  rw [mul_sum]
  apply sum_le_sum
  intro U i
  rw [← card_filter,← sum_filter,eq _ i]
  have := s _ i
  exact le_trans (by omega) (bound _ i)

theorem localFour (cap : Cap G) (free : G.CliqueFree 5)
    (sub : I ⊆ pieces G) (T : Triple G Q) (ne : I.Nonempty)
    (big : 3 * #I ≤ ∑ U ∈ I, links G U Q)
    (edges : ∀ U ∈ I, lowPair G U ∧ Q ∈ near G U) (old : Paint G f) :
    ∃ g, Paint G g ∧ (∀ x ∉ Q, g x = f x) ∧ ∀ U ∈ I, ListCol G U (lists G g) := by
  obtain ⟨a,b,c,ab,ac,bc,eq⟩ := card_eq_three.mp T.size
  have M : Board G Q a b c f := ⟨T,ab,ac,bc,eq,old⟩
  let F := fun x => ∑ U ∈ I, degIn G U x
  have le (z) (l : z ∈ Q) : F z ≤ 3 := by
    have lo (x) (m : x ∈ I.biUnion id) : x ∉ highs G := by
      obtain ⟨U,i,j⟩ := mem_biUnion.mp m
      exact pieceLow (sub i) j
    have r := portBound T lo z l
    change (∑ U ∈ I, degIn G (id U) z) ≤ 3
    simp only [degIn,anchors,card_filter] at r ⊢
    rwa [sum_biUnion (piecesDisjoint sub)] at r
  have la := le a (by simp [eq])
  have lb := le b (by simp [eq])
  have lc := le c (by simp [eq])
  have mass : (∑ U ∈ I, links G U Q) = F a + F b + F c := by
    unfold links F
    rw [sum_congr rfl (fun U (_ : U ∈ I) => reverseSum G U Q)]
    simp only [eq,sum_insert (show a ∉ ({b,c} : Finset V) by simp [ab,ac]),
      sum_pair bc,sum_add_distrib,add_assoc]
  have price : (∑ U ∈ I, mass3 G U a b c) = F a + 8 * F b + 64 * F c := by
    simp only [mass3,F,sum_add_distrib,← mul_sum]
  have ok (p) (t : p ∈ turns) (k : ∀ U ∈ I, ListCol G U (lists G (turn4 Q a b f p))) :
      ∃ g, Paint G g ∧ (∀ x ∉ Q, g x = f x) ∧ ∀ U ∈ I, ListCol G U (lists G g) :=
    ⟨_,M.paint (turnShape _ t),fun _ l => ite_eq_right l,k⟩
  have get (U) (m : U ∈ I) := M.record cap free (sub m) (edges _ m).1 (edges _ m).2
  have h := card_pos.mpr ne
  have cases : #I = 1 ∨ #I = 2 ∨ #I = 3 := by omega
  rcases cases with r|r|r
  · obtain ⟨U,i⟩ := card_eq_one.mp r
    obtain ⟨l,r,t,_,s⟩ := get U (by simp [i])
    obtain ⟨p,m,d⟩ := t.one
    apply ok p m
    simpa [i] using s p m d
  · obtain ⟨U,A,n,i⟩ := card_eq_two.mp r
    obtain ⟨l,r,t,u,s⟩ := get U (by simp [i])
    obtain ⟨y,z,v,w,k⟩ := get A (by simp [i])
    rw [i,sum_pair n,← u,← w] at price
    obtain ⟨p,m,d,e⟩ := t.two v (by rw [price]; simp only [fits2,Bool.and_eq_true,decide_eq_true_eq]; omega)
    apply ok p m
    simp only [i,mem_insert,mem_singleton]
    rintro _ (rfl|rfl)
    · exact s p m d
    exact k p m e
  obtain ⟨U,A,B,ua,ub,ab',i⟩ := card_eq_three.mp r
  obtain ⟨l,r',t,u,s⟩ := get U (by simp [i])
  obtain ⟨y,z,v,w,k⟩ := get A (by simp [i])
  obtain ⟨j,o,h',a',b'⟩ := get B (by simp [i])
  rw [i,sum_insert (by simp [ua,ub]),sum_pair ab',← u,← w,← a'] at price
  obtain ⟨p,m,d,e,g⟩ := t.three v h' (by omega)
  apply ok p m
  simp only [i,mem_insert,mem_singleton]
  rintro _ (rfl|rfl|rfl)
  · exact s p m d
  · exact k p m e
  exact b' p m g

end Reopen.Door.Clear.Tri.Signed
