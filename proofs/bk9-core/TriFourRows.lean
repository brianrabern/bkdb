import TriTwo

/-! Rotate two of three triangles. Four rows forbid at most eight of the nine shifts. -/
namespace Reopen.Door.Clear.Tri.Signed
open SimpleGraph Finset Function BK9 BK9.GallaiForest
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U A B : Finset V} {x y z u v i j k r : V} {L : V → Finset ℕ} {w : V → ℤ}

open LowEdge
variable {D E S : Finset V} {f g h : V → ℕ} {a b c d w : V}

abbrev Turns := Fin 3 × Fin 3

def rainbow (a b c : Fin 3) (p : Turns) :=
  a + p.1 ≠ b + p.2 ∧ a + p.1 ≠ c ∧ b + p.2 ≠ c

theorem twoTurns (a b c : Fin 3) : #(univ.filter (rainbow a b c)) ≤ 2 := by
  let F := fun p : Turns => a + p.1
  let S := univ.filter (rainbow a b c)
  have inj : Set.InjOn F ↑S := by
    intro p hp q hq e
    have h := (mem_filter.mp hp).2
    have k := (mem_filter.mp hq).2
    have r : p.1 = q.1 := add_left_cancel e
    have small : #(((univ : Finset (Fin 3)).erase c).erase (a + p.1)) ≤ 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨h.2.1,mem_univ _⟩),card_erase_of_mem (mem_univ _)]
      decide
    apply Prod.ext r
    apply add_left_cancel (a := b)
    apply card_le_one.mp small
    · exact mem_erase.mpr ⟨h.1.symm,mem_erase.mpr ⟨h.2.2,mem_univ _⟩⟩
    rw [r]
    exact mem_erase.mpr ⟨k.1.symm,mem_erase.mpr ⟨k.2.2,mem_univ _⟩⟩
  have sub : S.image F ⊆ univ.erase c := by
    intro z m
    obtain ⟨p,h,rfl⟩ := mem_image.mp m
    exact mem_erase.mpr ⟨(mem_filter.mp h).2.2.1,mem_univ _⟩
  have := card_le_card sub
  rw [card_image_iff.mpr inj,card_erase_of_mem (mem_univ _)] at this
  exact this

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem fourTurns (Y : Finset V) (small : #Y ≤ 4) (a b c : V → Fin 3) :
    ∃ p, ∀ x ∈ Y, ¬rainbow (a x) (b x) (c x) p := by
  classical
  let W := fun x => univ.filter (rainbow (a x) (b x) (c x))
  have h : #(Y.biUnion W) ≤ ∑ _x ∈ Y, 2 :=
    card_biUnion_le.trans (sum_le_sum fun x _ => twoTurns _ _ _)
  rw [sum_const,smul_eq_mul] at h
  obtain ⟨p,_,n⟩ := exists_mem_notMem_of_card_lt_card
    (show #(Y.biUnion W) < #(univ : Finset Turns) by rw [show #(univ : Finset Turns) = 9 by decide]; omega)
  exact ⟨p,fun x m k => n (mem_biUnion.mpr ⟨x,m,mem_filter.mpr ⟨mem_univ _,k⟩⟩)⟩

variable {X Y : Finset V} {T : Finset (Finset V)}

theorem smallAux (cov : ∀ x, G.degree x = 5 → ∃ Q, x ∈ Q ∧ Triple G Q) (sd : S = D ∪ Y)
    (ind : ∀ x ∈ Y, ∀ y ∈ Y, ¬G.Adj x y)
    (lo : ∀ x ∈ Y, degIn G D x = 3)
    (hi : D ⊆ highs G) (ts : ∀ Q ∈ T, Triple G Q)
    (cover : D ⊆ T.biUnion id)
    (single : ∀ Q ∈ T, ∀ x ∈ Y, Single G Q x)
    (sm : #T ≤ 3) (k : #Y ≤ 4) : ColOn G S 3 := by
  obtain ⟨f,F⟩ := (fullMenu cov).start
  have rangeF (x) (l : x ∈ D) : f x < 3 := by
    obtain ⟨Q,m,T⟩ := cov x (mem_filter.mp (hi l)).2
    obtain ⟨g,t,r⟩ := F _ T
    rw [r _ m]; exact (shape T.size t).1 _ m
  let u : V → Fin 3 := fun x => ⟨f x % 3,Nat.mod_lt _ (by decide)⟩
  have proper (x) (m : x ∈ D) (y) (l : y ∈ D) (e : G.Adj x y) : u x ≠ u y := by
    intro eq
    exact ((fullMenu cov).paint F).2 _ (hi m) _ (hi l) e (by
      simpa [u,Nat.mod_eq_of_lt (rangeF x m),Nat.mod_eq_of_lt (rangeF y l)] using congrArg Fin.val eq)
  have one (x) (m : x ∈ Y) (Q) (l : Q ∈ T) : #(anchors G D x ∩ Q) ≤ 1 :=
    card_le_one.mpr fun _ a _ b => single Q l x m _ (mem_inter.mp a).2 _ (mem_inter.mp b).2
      (mem_anchors.mp (mem_inter.mp a).1).2.symm (mem_anchors.mp (mem_inter.mp b).1).2.symm
  have onto (x) (m : x ∈ Y) (J : Finset (Finset V)) (sub : J ⊆ T)
      (all : anchors G D x ⊆ J.biUnion id) : 3 ≤ #J := by
    have a : anchors G D x ⊆ J.biUnion (fun Q => anchors G D x ∩ Q) := by
      intro y l
      obtain ⟨Q,t,s⟩ := mem_biUnion.mp (all l)
      exact mem_biUnion.mpr ⟨Q,t,mem_inter.mpr ⟨l,s⟩⟩
    have r := (card_le_card a).trans (card_biUnion_le.trans
      (sum_le_sum fun Q i => one x m Q (sub i)))
    simpa [← lo x m,degIn] using r
  rcases Y.eq_empty_or_nonempty with n|⟨v,m⟩
  · rw [sd,n,union_empty]
    exact ⟨f,rangeF,fun _ i _ j => ((fullMenu cov).paint F).2 _ (hi i) _ (hi j)⟩
  have hit (x) (l : x ∈ Y) (Q) (h : Q ∈ T) : ∃ a ∈ anchors G D x, a ∈ Q := by
    by_contra! none
    have lower := onto x l (T.erase Q) (erase_subset ..) (by
      intro y i
      obtain ⟨R,s,k⟩ := mem_biUnion.mp (cover (mem_anchors.mp i).1)
      exact mem_biUnion.mpr ⟨R,mem_erase.mpr ⟨fun e => none _ i (e ▸ k),s⟩,k⟩)
    rw [card_erase_of_mem h] at lower
    omega
  have lower := onto v m T (Subset.refl _) ((filter_subset ..).trans cover)
  obtain ⟨A,B,C,ab,ac,bc,eq⟩ := card_eq_three.mp (show #T = 3 by omega)
  have ma : A ∈ T := by simp [eq]
  have mb : B ∈ T := by simp [eq]
  have mc : C ∈ T := by simp [eq]
  have sep {A B : Finset V} (i : A ∈ T) (j : B ∈ T) (d : A ≠ B) {s t : V}
      (a : s ∈ A) (b : t ∈ B) : s ≠ t := by
    rintro rfl
    exact d ((ts _ i).same (ts _ j) a b)
  have pick (Q) (l : Q ∈ T) (x) : ∃ y, x ∈ Y → y ∈ anchors G D x ∧ y ∈ Q := by
    by_cases r : x ∈ Y
    · obtain ⟨a,i,j⟩ := hit _ r _ l
      exact ⟨a,fun _ => ⟨i,j⟩⟩
    exact ⟨x,fun i => (r i).elim⟩
  choose a ha using pick A ma
  choose b hb using pick B mb
  choose c hc using pick C mc
  obtain ⟨p,z⟩ := fourTurns Y k (u ∘ a) (u ∘ b) (u ∘ c)
  let g := fun x => u x + (if x ∈ A then p.1 else if x ∈ B then p.2 else 0)
  have edge (x) (i : x ∈ D) (y) (j : y ∈ D) (e : G.Adj x y) : g x ≠ g y := by
    have iff (Q) (l : Q ∈ T) : x ∈ Q ↔ y ∈ Q :=
      ⟨fun r => (ts _ l).closed _ r _ (mem_filter.mp (hi j)).2 e,
       fun r => (ts _ l).closed _ r _ (mem_filter.mp (hi i)).2 e.symm⟩
    simpa [g,iff A ma,iff B mb] using proper x i y j e
  have spare (x) : ∃ d : Fin 3, x ∈ Y → ∀ y ∈ D, G.Adj x y → d ≠ g y := by
    by_cases i : x ∈ Y
    · have av := ha _ i
      have bv := hb _ i
      have cv := hc _ i
      have miss : ¬Set.InjOn g ↑(anchors G D x) := by
        intro inj
        have n := inj.ne av.1 bv.1 (sep ma mb ab av.2 bv.2)
        have r := inj.ne av.1 cv.1 (sep ma mc ac av.2 cv.2)
        have t := inj.ne bv.1 cv.1 (sep mb mc bc bv.2 cv.2)
        apply z x i
        have ba : b x ∉ A := fun j => ab ((ts _ ma).same (ts _ mb) j bv.2)
        have ca : c x ∉ A := fun j => ac ((ts _ ma).same (ts _ mc) j cv.2)
        have cb : c x ∉ B := fun j => bc ((ts _ mb).same (ts _ mc) j cv.2)
        simpa [rainbow,g,av.2,bv.2,ba,ca,cb] using And.intro n (And.intro r t)
      have h := lt_of_le_of_ne (card_image_le (s := anchors G D x) (f := g))
        (fun t => miss (card_image_iff.mp t))
      obtain ⟨d,_,o⟩ := exists_mem_notMem_of_card_lt_card
        (show #((anchors G D x).image g) < #(univ : Finset (Fin 3)) by
          rw [card_univ,Fintype.card_fin]; exact lt_of_lt_of_eq h (lo x i))
      exact ⟨d,fun _ y l e r => o (mem_image.mpr ⟨y,mem_anchors.mpr ⟨l,e⟩,r.symm⟩)⟩
    exact ⟨0,fun m => (i m).elim⟩
  choose d left using spare
  let w := fun x => if x ∈ Y then d x else g x
  refine ⟨fun x => (w x).val,fun _ _ => Fin.isLt _,fun x i y j e r => ?_⟩
  rw [sd] at i j
  have t : w x = w y := Fin.ext r
  unfold w at t
  split_ifs at t with l h h
  · exact ind _ l _ h e
  · exact left _ l _ ((mem_union.mp j).resolve_right h) e t
  · exact left _ h _ ((mem_union.mp i).resolve_right l) e.symm t.symm
  exact edge _ ((mem_union.mp i).resolve_right l) _ ((mem_union.mp j).resolve_right h) e t

end Reopen.Door.Clear.Tri.Signed
