import AgreementMinority

namespace BK9.V3.Agreement.Column
open Finset SimpleGraph GallaiForest
open Reopen.Door.Clear.Tri Reopen.Door.Clear.Tri.Signed
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D A B : Finset V} {i j v : V} {L M N : V → Finset ℕ} {a b : ℕ}

def NoSolo (D : Finset V) (a : ℕ) (L M N : V → Finset ℕ) :=
  ∀ i ∈ D, oddAt a L M N i → ∃ j ∈ D, j ≠ i ∧ oddAt a L M N j

theorem merge (s : Stuck G D L) (t : Stuck G D M) (u : Stuck G D N)
    (f : Fixed D L M a b) (g : Fixed D M N a b) (ne : a ≠ b)
    (c : ConnOn G D) (p : SplitAt G D A B v)
    (left : NoSolo A a (restrictAt G A L v) (restrictAt G A M v) (restrictAt G A N v))
    (right : NoSolo B a (restrictAt G B L v) (restrictAt G B M v) (restrictAt G B N v)) :
    NoSolo D a L M N := by
  intro i m k
  by_contra! only
  have side {Y Z} (q : SplitAt G D Y Z v)
      (l : NoSolo Y a (restrictAt G Y L v) (restrictAt G Y M v) (restrictAt G Y N v))
      (r : NoSolo Z a (restrictAt G Z L v) (restrictAt G Z M v) (restrictAt G Z N v))
      (n : i ∈ Y)
      (o : oddAt a (restrictAt G Y L v) (restrictAt G Y M v) (restrictAt G Y N v) i) :
      False := by
    obtain ⟨j,h,d,w⟩ := l _ n o
    by_cases e : j = v
    · subst j
      rcases (shift s t u f g ne c q).2 w with hit|hit
      · exact only _ (q.sub h) d hit
      obtain ⟨z,lz,rn,ok⟩ := r _ q.rev.mem hit
      have diff : z ≠ i := by
        rintro rfl
        exact rn (mem_singleton.mp (q.meet ▸ mem_inter.mpr ⟨n,lz⟩))
      exact only _ (q.rev.sub lz) diff (by simpa [oddAt,restrictAt,rn] using ok)
    exact only _ (q.sub h) d (by simpa [oddAt,restrictAt,e] using w)
  by_cases eq : i = v
  · subst i
    rcases (shift s t u f g ne c p).1 k with l|r
    · exact side p left right p.mem l
    exact side p.rev right left p.rev.mem r
  rw [← p.join] at m
  rcases mem_union.mp m with l|r
  · exact side p left right l (by simpa [oddAt,restrictAt,eq] using k)
  exact side p.rev right left r (by simpa [oddAt,restrictAt,eq] using k)

theorem noSolo (s : Stuck G D L) (t : Stuck G D M) (u : Stuck G D N)
    (f : Fixed D L M a b) (g : Fixed D M N a b) (ne : a ≠ b) (c : ConnOn G D) :
    NoSolo D a L M N := by
  induction D using Finset.strongInduction generalizing L M N with
  | H D ih =>
    by_cases two : TwoConnOn G D
    · intro i m k
      have sz : 1 < D.card := by
        by_contra! le
        have e := eq_of_subset_of_card_le (singleton_subset_iff.mpr m) (le.trans (card_singleton i).ge)
        have d : degIn G D i = 0 := by rw [← e]; simp [degIn,anchors]
        have l := card_eq_zero.mp ((s.value i c m).trans d)
        have r := card_eq_zero.mp ((t.value i c m).trans d)
        exact k.1 (by rw [l,r])
      obtain ⟨j,n,r⟩ := exists_mem_ne sz i
      obtain ⟨_,l⟩ := lists_equal two ⟨i,m⟩ s.room s.no
      obtain ⟨_,q⟩ := lists_equal two ⟨i,m⟩ t.room t.no
      obtain ⟨_,w⟩ := lists_equal two ⟨i,m⟩ u.room u.no
      exact ⟨j,n,r,by simpa [oddAt,(l j n).1,(l i m).1,(q j n).1,(q i m).1,
        (w j n).1,(w i m).1] using k⟩
    have ex : ¬∀ v ∈ D, ConnOn G (D.erase v) := fun h => two ⟨c,h⟩
    unfold ConnOn at ex
    push Not at ex
    obtain ⟨v,m,x,h,y,r,d⟩ := ex
    have p := cutAt (G := G) m h
    have l : insert v (region G (D.erase v) x) ⊂ D := by
      refine ⟨p.sub,fun k => d (inRegion.mp ?_)⟩
      exact (mem_insert.mp (k (mem_erase.mp r).2)).resolve_left (mem_erase.mp r).1
    have q : D \ region G (D.erase v) x ⊂ D :=
      ⟨p.rev.sub,fun k => (mem_sdiff.mp (k (mem_erase.mp h).2)).2 (inRegion.mpr .refl)⟩
    apply merge s t u f g ne c p
    · exact ih _ l (s.side p c) (t.side p c) (u.side p c) (f.side s t c p) (g.side t u c p) (p.conn c)
    exact ih _ q (s.side p.rev c) (t.side p.rev c) (u.side p.rev c)
      (f.side s t c p.rev) (g.side t u c p.rev) (p.rev.conn c)
end BK9.V3.Agreement.Column
