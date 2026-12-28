import AgreementEnds

/-! Turning the first leaf into an interchangeable pair. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest Function
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S T R : Finset V} {x y z i : V} {c : V → ℕ}

theorem onlyColor (crit : CriticalOn G S) (low : T ⊆ lowPart G 4 S)
    (cn : ConnOn G T) (hc : FourOn G (S \ T) c) (m : i ∈ T)
    (d : degIn G T i ≤ 1) {a b} (ha : a ∈ residual G S T c i)
    (hb : b ∈ residual G S T c i) : a = b := by
  have bound := residual_degree low c
  have k : #(residual G S T c i) ≤ degIn G T i :=
    le_of_not_gt fun gt => Common.blocked crit hc (listCol_of_surplus cn bound m gt)
  exact card_le_one.mp (k.trans d) a ha b hb

theorem extendOne (hc : FourOn G R c) (o : x ∉ R) {a} (k : a ∈ Grid.free G R c x) :
    FourOn G (insert x R) (update c x a) := by
  have diff {v} (n : v ∈ R) : v ≠ x := fun e => o (e ▸ n)
  have avoid {v} (n : v ∈ R) (e : G.Adj x v) : a ≠ c v :=
    fun h => (mem_sdiff.mp k).2 (mem_image.mpr ⟨v,mem_anchors.mpr ⟨n,e⟩,h.symm⟩)
  constructor
  · intro u m
    rcases mem_insert.mp m with rfl|m
    · rw [update_self]; exact mem_range.mp (mem_sdiff.mp k).1
    rw [update_of_ne (diff m)]; exact hc.bound u m
  intro u m v n e
  rcases mem_insert.mp m with rfl|l <;> rcases mem_insert.mp n with rfl|r
  · exact (e.ne rfl).elim
  · rw [update_self,update_of_ne (diff r)]; exact avoid r e
  · rw [update_self,update_of_ne (diff l)]; exact (avoid l e.symm).symm
  rw [update_of_ne (diff l),update_of_ne (diff r)]
  exact hc.valid u l v r e

/-- A low leaf and its exterior neighbor trade colors in every
coloring with the rest of the connected low set omitted. -/
def Turn (G : SimpleGraph V) (R : Finset V) (x y : V) :=
  ∀ c, FourOn G R c → ∃ f, FourOn G R f ∧ f x = c y ∧ f y = c x ∧
    ∀ i ∈ R, i ≠ x → i ≠ y → f i = c i

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem Turn.rev (p : Turn G R x y) : Turn G R y x := by
  intro c hc
  obtain ⟨d,h,l,r,k⟩ := p c hc
  exact ⟨d,h,r,l,fun i m a b => k i m b a⟩

theorem leafTurn (crit : CriticalOn G S) (low : T ⊆ lowPart G 4 S) (cn : ConnOn G T)
    (m : y ∈ T) (d : degIn G T y ≤ 1) (sx : x ∈ S \ T)
    (e : G.Adj x y) (dx : degIn G (S \ T) x ≤ 2) : Turn G (S \ T.erase y) x y := by
  intro c hc
  have sy := (mem_filter.mp (low m)).1
  have yo : y ∉ S \ T := fun h => (mem_sdiff.mp h).2 m
  have eq : S \ T.erase y = insert y (S \ T) := by ext; simp; grind
  rw [eq] at hc ⊢
  have sub : S \ T ⊆ insert y (S \ T) := subset_insert ..
  have old : FourOn G (S \ T) c := hc.restrict sub (fun _ _ _ _ e => e)
  have few : #(insert (c x) ((anchors G (S \ T) x).image c)) < #(range 4) := by
    rw [card_range]
    exact (card_insert_le ..).trans_lt (by
      have := card_image_le (s := anchors G (S \ T) x) (f := c)
      unfold degIn at dx
      omega)
  obtain ⟨a,ma,no⟩ := exists_mem_notMem_of_card_lt_card few
  rw [mem_insert,not_or] at no
  let g := update c x a
  have cg : FourOn G (S \ T) g := by
    have k := extendOne (old.restrict (erase_subset x _) (fun _ _ _ _ e => e))
      (notMem_erase x _) (show a ∈ Grid.free G ((S \ T).erase x) c x from
        mem_sdiff.mpr ⟨ma,fun n => by
          obtain ⟨i,l,b⟩ := mem_image.mp n
          exact no.2 (mem_image.mpr ⟨i,mem_anchors.mpr
            ⟨(mem_erase.mp (mem_anchors.mp l).1).2,(mem_anchors.mp l).2⟩,b⟩)⟩)
    rwa [insert_erase sx] at k
  have hit : x ∈ anchors G (S \ T) y := mem_anchors.mpr ⟨sx,e.symm⟩
  have av : a ∈ residual G S T c y := by
    refine mem_sdiff.mpr ⟨ma,?_⟩
    intro n
    obtain ⟨i,l,b⟩ := mem_image.mp n
    by_cases t : i = x
    · subst i; exact no.1 b.symm
    exact t (crit.no_repetition low cn cg m l hit (by simp [g,t,b]))
  have prior : c y ∈ residual G S T c y := by
    refine mem_sdiff.mpr ⟨mem_range.mpr (hc.bound _ (mem_insert_self ..)),?_⟩
    intro n
    obtain ⟨i,l,b⟩ := mem_image.mp n
    exact hc.valid _ (sub (mem_anchors.mp l).1) _ (mem_insert_self ..) (mem_anchors.mp l).2.symm b
  have ac := onlyColor crit low cn old m d av prior
  have spare : c x ∈ Grid.free G (S \ T) g y := by
    refine mem_sdiff.mpr ⟨mem_range.mpr (old.bound _ sx),?_⟩
    intro n
    obtain ⟨i,l,b⟩ := mem_image.mp n
    by_cases t : i = x
    · subst i; exact no.1 (by simpa [g] using b)
    exact t (crit.no_repetition low cn old m l hit (by simpa [g,t] using b))
  exact ⟨_,extendOne cg yo spare,by simp [g,e.ne,ac],by simp,
    fun i _ a b => by simp [g,a,b]⟩


namespace Turn
variable (p : Turn G (S \ T) x y) (crit : CriticalOn G S) (low : T ⊆ lowPart G 4 S)
    (cn : ConnOn G T) (sx : x ∈ S \ T) (sy : y ∈ S \ T)
include p crit low sx sy

theorem spare (connected : ConnOn G T) (xy : G.Adj x y) (hc : FourOn G (S \ T) c) (m : i ∈ T)
    (e : G.Adj i x) (n : ¬ G.Adj i y) : c y ∈ residual G S T c i := by
  obtain ⟨f,k,a,_,b⟩ := p c hc
  refine mem_sdiff.mpr ⟨mem_range.mpr (hc.bound _ sy),?_⟩
  intro h
  obtain ⟨j,t,l⟩ := mem_image.mp h
  obtain ⟨jm,g⟩ := mem_anchors.mp t
  have jy : j ≠ y := fun q => n (q ▸ g)
  have u := mem_anchors.mpr (show x ∈ S \ T ∧ G.Adj i x from ⟨sx,e⟩)
  by_cases jx : j = x
  · subst j
    exact hc.valid _ sx _ sy xy l
  exact jx (crit.no_repetition low connected k m t u (by rw [b j jm jx jy,l,a]))

theorem apart (two : TwoConnOn G T) (xy : G.Adj x y) (m : i ∈ T)
    (e : G.Adj i x) (n : ¬ G.Adj i y) (d : 0 < degIn G T y) : False := by
  obtain ⟨j,l,r⟩ := degIn_pos_iff.mp d
  obtain ⟨c,b,k⟩ := crit.colour_proper (sdiff_ssubset (low.trans (filter_subset ..)) ⟨i,m⟩)
  have hc : FourOn G (S \ T) c := ⟨b,k⟩
  have good := p.spare crit low sx sy two.1 xy hc m e n
  obtain ⟨W,h⟩ := crit.common_list low two ⟨i,m⟩ hc
  rw [(h i m).1,← (h j l).1] at good
  exact (mem_sdiff.mp good).2 (mem_image.mpr ⟨y,mem_anchors.mpr ⟨sy,r.symm⟩,rfl⟩)

theorem leaf [Finite V] (h : Least G S) (connected : ConnOn G T) (xy : G.Adj x y)
    (m : i ∈ T) (e : G.Adj i x) (n : ¬ G.Adj i y) (leaf : degIn G T i ≤ 1)
    (dy : degIn G (S \ T) y ≤ 3) (other : ∃ j ∈ T, j ≠ i) : False := by
  obtain ⟨j,t,b⟩ := other
  have sm := (mem_filter.mp (low m)).1
  have sub : insert i (S \ T) ⊂ S :=
    ⟨insert_subset sm sdiff_subset,fun g => (mem_sdiff.mp
      ((mem_insert.mp (g (mem_filter.mp (low t)).1)).resolve_left b)).2 t⟩
  have pos : 0 < degIn G T i := by
    obtain ⟨w,a,v,l,_,g⟩ := exists_crossing connected (singleton_subset_iff.mpr m)
      (singleton_nonempty _) t (by simpa using b)
    exact degIn_pos_iff.mpr ⟨v,l,mem_singleton.mp a ▸ g⟩
  have small : degIn G (insert i (S \ T)) i ≤ 3 := by
    have s := degIn_union (G := G) (disjoint_sdiff (s := T) (t := S)) i
    rw [union_sdiff_of_subset (low.trans (filter_subset ..)),(mem_filter.mp (low m)).2] at s
    have eq : anchors G (insert i (S \ T)) i = anchors G (S \ T) i := by
      ext w; simp only [mem_anchors,mem_insert]; constructor
      · rintro ⟨a,g⟩; exact ⟨a.resolve_left g.ne.symm,g⟩
      exact fun a => ⟨.inr a.1,a.2⟩
    unfold degIn
    rw [eq]
    exact show degIn G (S \ T) i ≤ 3 by omega
  have line : degIn G (insert i (S \ T)) y ≤ 3 := by
    apply le_trans _ dy
    apply card_le_card
    intro w l
    obtain ⟨a,g⟩ := mem_anchors.mp l
    exact mem_anchors.mpr ⟨(mem_insert.mp a).resolve_left (fun r => n (r ▸ g.symm)),g⟩
  have oi : i ≠ y := fun q => (mem_sdiff.mp sy).2 (q ▸ m)
  obtain ⟨c,v,diff⟩ := h.flexible sub (mem_insert_self ..) (mem_insert_of_mem sy) oi small line
  have hc : FourOn G (S \ T) c := v.restrict (subset_insert i _) (fun _ _ _ _ e => e)
  have available : c i ∈ residual G S T c i := by
    refine mem_sdiff.mpr ⟨mem_range.mpr (v.bound _ (mem_insert_self ..)),?_⟩
    intro q
    obtain ⟨w,a,g⟩ := mem_image.mp q
    obtain ⟨u,f⟩ := mem_anchors.mp a
    exact v.valid _ (mem_insert_of_mem u) _ (mem_insert_self ..) f.symm g
  exact diff (onlyColor crit low connected hc m leaf available
    (p.spare crit low sx sy connected xy hc m e n))

end Turn
end BK9.V3.Agreement
