import Reverse.Origins

/-! B reverse-006, conditional only on the indicated five-colour theorem. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D Q P R T E L J : Finset V} {x y z p q : V} {a b c d : Board V}

omit [Fintype V] in
theorem three_bound (k : G.IsNClique 3 T) (tx : x ∈ T)
    (n : ∀ v ∈ E, G.Adj x v → v ∈ T) :
    degIn G E x ≤ 2 ∧ (x ∈ E → 2 ≤ degIn G E x → T ⊆ E) := by
  have s : anchors G E x ⊆ T.erase x := fun _ h => mem_erase.mpr
    ⟨(mem_anchors.mp h).2.ne.symm,n _ (mem_anchors.mp h).1 (mem_anchors.mp h).2⟩
  have eq : (T.erase x).card = 2 := by rw [card_erase_of_mem tx,k.card_eq]
  refine ⟨(card_le_card s).trans eq.le,fun hx l => ?_⟩
  have u := eq_of_subset_of_card_le s (eq.le.trans l)
  have e : T.erase x ⊆ E := u ▸ (show anchors G E x ⊆ E from filter_subset ..)
  exact (insert_erase tx) ▸ insert_subset hx e

theorem Last.shape (l : Last G a b) (g : Minimum G) (f : G.CliqueFree 7) (n : Nested)
    (w : Play G b E) : Shape G b.J E := by
  classical
  have ref := l.reach.choose_spec.start_ready
  let C := E.filter (Charged G a)
  have paths := w.paths l.toDisplaced g f (show C ⊆ E from filter_subset ..)
    (fun _ hx => (mem_filter.mp hx).2)
  have cases' (v : V) (hv : v ∈ E) : Origin G a v ∨ Charged G a v :=
    or_iff_not_imp_right.mpr (l.origin g f n w hv)
  have close (T : Finset V) (ts : T ∈ tags G a.X a.U) (x : V) (xt : x ∈ T) :
      ∀ v ∈ E, G.Adj x v → v ∈ T :=
    fun _ hv e => (mem_tags.mp ts).reference xt (cases' _ hv) e g f ref
  constructor
  · intro x hx
    rcases cases' x hx with ⟨T,t,xt,_⟩|u
    · exact (three_bound (mem_tags.mp t).three xt (close T t x xt)).1
    have s : anchors G E x ⊆ anchors G C x := by
      intro y hy
      obtain ⟨h,e⟩ := mem_anchors.mp hy
      refine mem_anchors.mpr ⟨mem_filter.mpr ⟨h,?_⟩,e⟩
      rcases cases' y h with ⟨T,t,yt,_⟩|k
      · exact False.elim ((mem_tags.mp t).no_charge (close T t y yt _ hx e.symm) u)
      exact k
    exact (card_le_card s).trans (paths.1 x (mem_filter.mpr ⟨hx,u⟩))
  · intro S s h d
    have k : ¬ S ⊆ C := by
      intro v
      obtain ⟨x,hx,le⟩ := paths.2 S v h
      have := d x hx
      omega
    obtain ⟨x,hx,m⟩ := not_subset.mp k
    obtain ⟨T,t,xt,_⟩ := (cases' _ (s hx)).resolve_right (fun z => m (mem_filter.mpr ⟨s hx,z⟩))
    have ct := (mem_tags.mp t).three
    exact ⟨T,(three_bound ct xt (fun y hy => close T t x xt y (s hy))).2 hx (d _ hx),ct⟩
  intro Q s c v h adj
  have k : ¬ Q ⊆ C := fun u => paths.no_clique u c.card_eq.ge (fun _ a _ b => c.isClique a b)
  obtain ⟨x,hx,m⟩ := not_subset.mp k
  obtain ⟨T,t,xt,S,lab⟩ := (cases' _ (s hx)).resolve_right (fun z => m (mem_filter.mpr ⟨s hx,z⟩))
  have eq : Q = T := by
    refine eq_of_subset_of_card_le ?_ (by rw [lab.three.card_eq,c.card_eq])
    intro y hy
    by_cases e : x = y
    · exact e ▸ xt
    exact close T t x xt y (s hy) (c.isClique hx hy e)
  subst Q
  obtain ⟨W,hW,ll⟩ := (l.reach.agree.labels S).mp ⟨T,t,lab⟩
  have dj : Disjoint b.J W := by
    apply disjoint_left.mpr
    intro y hy hw
    have u : y ∈ b.H.erase b.y := (mem_tags.mp hW).sub hw
    rw [Board.opened (b := b) l.reach.ready.focus.rem] at u
    exact mem_compl.mp u hy
  exact lab.no_common ll f (s.trans w.opt.menu.sub) dj h adj

theorem minimum_seven_of_nested (n : Nested) (g : Minimum G) : ∃ Q, G.IsNClique 7 Q := by
  by_contra! f
  obtain ⟨a,r⟩ := g.ready f
  obtain ⟨b,l⟩ := r.last
  obtain ⟨E,w⟩ := l.reach.ready.play g f (l.toTop.clear g f n).2
  exact w.opt.menu.impossible n (l.shape g f n w)

theorem reduction_of_nested (n : Nested) : Reduction :=
  fun _ _ _ _ _ g => minimum_seven_of_nested n g

end BK9.Reverse
