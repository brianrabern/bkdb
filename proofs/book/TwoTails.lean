import BitCycles
import BitDrain
import FourBrooks
import OneArrow

/-! # Two tails per low cycle, one per tree of fours

Reserve two different contacts, with one outgoing arrow at each.
To break a common palette of size two we need a contact whose colour
is outside one row. Even if both reserved contacts occur together
we can always put the tails in the prescribed places.
-/
namespace ThreeEdges.Arrows
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest
open ThreeEdges.Fours ThreeEdges.Cut ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S H L D : Finset V}

def ConstantRows (G : SimpleGraph V) [DecidableRel G.Adj] (H D : Finset V) (c : V → ℕ) :=
  ∀ i ∈ D, ∀ j ∈ D, (anchors G H i).image c = (anchors G H j).image c

theorem aim (rows : ∀ i ∈ D, degIn G H i = 2)
    {x y : V} (a : x ∈ ports G H D) (b : y ∈ ports G H D) (n : x ≠ y)
    (third : ∃ z ∈ H, 0 < degIn G D z ∧ z ≠ x ∧ z ≠ y) :
    ∃ u ∈ H, ∃ v ∈ H, x ≠ u ∧ y ≠ v ∧
      ∀ c : V → ℕ, c x ≠ c u → c y ≠ c v → ¬ConstantRows G H D c := by
  obtain ⟨xh,hx⟩ := mem_filter.mp a
  obtain ⟨yh,hy⟩ := mem_filter.mp b
  obtain ⟨i,p,ex⟩ := degIn_pos_iff.mp hx
  obtain ⟨j,q,ey⟩ := degIn_pos_iff.mp hy
  have xi : x ∈ anchors G H i := mem_anchors.mpr ⟨xh,ex.symm⟩
  have yj : y ∈ anchors G H j := mem_anchors.mpr ⟨yh,ey.symm⟩
  by_cases xy : x ∈ anchors G H j
  · obtain ⟨z,zh,pos,zx,zy⟩ := third
    obtain ⟨k,r,ez⟩ := degIn_pos_iff.mp pos
    have pair : ({x,y} : Finset V) = anchors G H j :=
      eq_of_subset_of_card_le (insert_subset xy (singleton_subset_iff.mpr yj))
        ((rows j q).le.trans (card_pair n).ge)
    refine ⟨z,zh,z,zh,zx.symm,zy.symm,?_⟩
    intro c l s same
    have hit := mem_image_of_mem c (show z ∈ anchors G H k from mem_anchors.mpr ⟨zh,ez.symm⟩)
    rw [same k r j q,← pair] at hit
    simp [Ne.symm l,Ne.symm s] at hit
  have card : ((anchors G H j).erase y).card = 1 := by
    rw [card_erase_of_mem yj,show (anchors G H j).card = 2 from rows j q]
  obtain ⟨z,t⟩ := card_eq_one.mp card
  have pair : insert y ({z} : Finset V) = anchors G H j := by rw [← t,insert_erase yj]
  have zj : z ∈ anchors G H j := pair ▸ mem_insert_of_mem (mem_singleton_self _)
  refine ⟨z,(mem_anchors.mp zj).1,x,xh,fun e => xy (e.symm ▸ zj),n.symm,?_⟩
  intro c l s same
  have hit := mem_image_of_mem c xi
  rw [same i p j q,← pair] at hit
  simp [l,Ne.symm s] at hit

variable [Fintype V]

/-- A tree of fours needs only one arrow. Other components ask for two. -/
abbrev Ticket (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) :=
  {e : Row G L × Bool // e.2 = false ∨ ¬ FourTree G e.1.val}

theorem reserve (cap : ∀ x ∈ H, degIn G L x ≤ 3)
    (budget : ∀ D, Component G L D →
      (if FourTree G D then 3 else 6) ≤ crossing G D H) :
    ∃ f : Ticket G L → V, Function.Injective f ∧
      ∀ e, f e ∈ ports G H e.val.1.val := by
  classical
  let R := Row G L
  let P := fun e : Ticket G L => ports G H e.val.1.val
  apply (all_card_le_biUnion_card_iff_existsInjective' P).mp
  intro A
  let B := A.biUnion P
  let w := fun (e : R × Bool) (x : V) =>
    if FourTree G e.1.val then (if e.2 then 0 else 2 * degIn G e.1.val x)
    else degIn G e.1.val x
  have each (e) (h : e ∈ A) : 6 ≤ ∑ x ∈ B, w e.val x := by
    have eq : ∑ x ∈ B, degIn G e.val.1.val x = crossing G e.val.1.val H := by
      apply sum_subset (show B ⊆ H from biUnion_subset.mpr fun _ _ => filter_subset ..)
      intro x a n
      exact Nat.eq_zero_of_not_pos fun pos =>
        n (mem_biUnion.mpr ⟨e,h,mem_filter.mpr ⟨a,pos⟩⟩)
    have b := budget _ e.val.1.property
    by_cases t : FourTree G e.val.1.val
    · have z := e.property.resolve_right (not_not.mpr t)
      simp only [w,t,z,↓reduceIte,Bool.false_eq_true,← mul_sum,eq] at b ⊢
      omega
    simpa only [w,ite_eq_right t,eq] using b
  have col (x) (h : x ∈ B) : ∑ e ∈ A, w e.val x ≤ 6 := by
    obtain ⟨e,_,k⟩ := mem_biUnion.mp h
    have u := (contact_sum (G := G) (L := L) x).trans (cap x (mem_filter.mp k).1)
    have incl := sum_le_sum_of_subset (f := fun j => w j x) (subset_univ (A.image Subtype.val))
    rw [sum_image (Subtype.val_injective.injOn),Fintype.sum_prod_type] at incl
    apply incl.trans
    have step (d : R) : ∑ i, w (d,i) x = 2 * degIn G d.val x := by
      by_cases t : FourTree G d.val <;> simp [w,t,two_mul]
    rw [sum_congr rfl (fun d _ => step d),← mul_sum]
    exact Nat.mul_le_mul_left 2 u
  have l := sum_le_sum each
  have r := sum_le_sum col
  rw [sum_const,smul_eq_mul,sum_comm] at l
  rw [sum_const,smul_eq_mul] at r
  change A.card ≤ B.card
  omega

/-- Families of cycles and trees of fours can be suppressed together. -/
def SimplePiece (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) :=
  FourTree G D ∨ ∀ i ∈ D, degIn G D i = 2

theorem suppress (ls : L ⊆ lo G S)
    (two : ∀ x ∈ S \ L, degIn G (S \ L) x ≤ 2)
    (join : ∀ x ∈ S \ L, ∀ y ∈ S \ L, ∀ z ∈ S \ L, x ≠ y → G.Adj x z → G.Adj y z → G.Adj x y)
    (cap : ∀ x ∈ S \ L, degIn G L x ≤ 3)
    (pieces : ∀ D, Component G L D → SimplePiece G D)
    (other : ∀ D, Component G L D → ∀ x ∈ S \ L, ∀ y ∈ S \ L, x ≠ y →
      ∃ z ∈ S \ L, 0 < degIn G D z ∧ z ≠ x ∧ z ≠ y) : ColOn G S 4 := by
  classical
  let U := S \ L
  let R := Row G L
  have reg (d : R) (n : ¬FourTree G d.val) := (pieces _ d.property).resolve_left n
  have budget (D) (h : Component G L D) :
      (if FourTree G D then 3 else 6) ≤ crossing G D U := by
    split
    next t => exact le_trans (by decide : 3 ≤ 4) (Fours.exits ls h t)
    next n =>
      rw [crossing_comm]
      exact (Bits.exits ls h (.inr (reg ⟨D,h⟩ n))).2.2
  obtain ⟨f,inj,hit⟩ := reserve cap budget
  have pick (d : R) : ∃ g : Bool → V, ∀ c : V → ℕ, (∀ z ∈ U, c z < 4) →
      (∀ i (a : i = false ∨ ¬FourTree G d.val), g i ∈ U →
        f ⟨(d,i),a⟩ ≠ g i → c (f ⟨(d,i),a⟩) ≠ c (g i)) →
      ListCol G d.val (residual G S L c) := by
    let s : Ticket G L := ⟨(d,false),.inl rfl⟩
    have xs : f s ∈ U := (mem_filter.mp (hit s)).1
    have enough (c) (i) (a : i ∈ d.val) : degIn G d.val i ≤ (residual G S L c i).card := by
      rw [d.property.degree a]
      exact residual_degree ls c _ (d.property.sub a)
    by_cases t : FourTree G d.val
    · obtain ⟨y,b,n⟩ : ∃ y ∈ U, 0 < degIn G d.val y ∧ f s ≠ y := by
        by_contra! no
        have le (x) (a : x ∈ U) (ne : x ≠ f s) : degIn G d.val x = 0 :=
          Nat.eq_zero_of_not_pos fun h => ne (no x a h).symm
        have k := Fours.exits ls d.property t
        change 4 ≤ ∑ x ∈ U, degIn G d.val x at k
        rw [sum_eq_single_of_mem (f s) xs le] at k
        exact (by decide : ¬4 ≤ 3) (k.trans ((degIn_mono d.property.sub _).trans (cap _ xs)))
      refine ⟨fun _ => y,?_⟩
      intro c bound rule
      by_contra no
      obtain ⟨k,_,same⟩ := t.constant _ ⟨fun _ _ => sdiff_subset,enough c,no⟩
      have forced (w) (i : w ∈ U) (p : 0 < degIn G d.val w) : c w = k := by
        obtain ⟨v,hv,e⟩ := degIn_pos_iff.mp p
        apply same v hv _ (mem_range.mpr (bound _ i))
        intro avail
        exact (mem_sdiff.mp avail).2 (mem_image_of_mem c (mem_anchors.mpr ⟨i,e.symm⟩))
      exact rule false (.inl rfl) b n.2
        ((forced _ xs (mem_filter.mp (hit s)).2).trans (forced _ b n.1).symm)
    let r : Ticket G L := ⟨(d,true),.inr t⟩
    have yr : f r ∈ U := (mem_filter.mp (hit r)).1
    have ne : f s ≠ f r := fun e =>
      Bool.false_ne_true (congrArg (fun j : Ticket G L => j.val.2) (inj e))
    have rows (i) (a : i ∈ d.val) : degIn G U i = 2 := by
      have h := degrees ls i
      rw [← d.property.degree a,reg d t i a,(mem_filter.mp (ls (d.property.sub a))).2] at h
      unfold U
      omega
    obtain ⟨u,hu,v,hv,nx,ny,use⟩ := aim rows (hit s) (hit r) ne (other _ d.property _ xs _ yr ne)
    refine ⟨fun i => if i then v else u,?_⟩
    intro c bound rule
    by_contra no
    obtain ⟨W,eq⟩ := lists_equal (two_regular d.property.conn (reg d t))
      d.property.nonempty (enough c) no
    have same (i) (a : i ∈ d.val) : (anchors G U i).image c = range 4 \ W := by
      rw [← (eq i a).1]
      exact (Finset.sdiff_sdiff_eq_self (image_subset_iff.mpr
        (fun z (k : z ∈ anchors G U i) => mem_range.mpr (bound z (mem_anchors.mp k).1)))).symm
    exact use c (rule false (.inl rfl) hu nx) (rule true (.inr t) hv ny)
      (fun i a j b => (same i a).trans (same j b).symm)
  choose g use using pick
  let toV := fun e : Ticket G L => g e.val.1 e.val.2
  let arrow := Function.extend f toV id
  have spec (e) : arrow (f e) = toV e := inj.extend_apply _ _ _
  obtain ⟨c,bound,proper⟩ := colour two join arrow
  have finish : ListCol G L (residual G S L c) := by
    apply list_components
    intro D h
    apply use ⟨D,h⟩ c bound
    intro i a b ne
    let e : Ticket G L := ⟨(⟨D,h⟩,i),a⟩
    exact proper _ (mem_filter.mp (hit e)).1 _ b (.inr ⟨ne,.inl (spec e)⟩)
  obtain ⟨d,k,p⟩ := glue (fun x a => mem_range.mpr (bound x a))
    (fun x a y b e => proper x a y b (.inl e)) finish
  exact ⟨d,fun _ h => mem_range.mp (k _ h),p⟩

theorem no_mixture (m : Core G S) (tri : ∀ x ∈ hi G S, degIn G (hi G S) x = 2)
    (pieces : ∀ D, Component G (lo G S) D → SimplePiece G D) : False := by
  apply m.crit.bad
  refine suppress (L := lo G S) Subset.rfl (fun x a => (tri x a).le)
    (fun x a y b z d => m.cluster x y z (high m a) (high m b) (high m d)) ?_ pieces ?_
  · intro x a
    have h := part (G := G) (S := S) x
    rw [tri x a,(high m a).2] at h
    omega
  intro D h x a y b n
  apply Fours.third m h Subset.rfl a b n
  have q := degIn_card (G := G) (show x ∈ hi G S from a)
  rw [tri x a] at q
  exact q

theorem no_cycles (m : Core G S) (tri : ∀ x ∈ hi G S, degIn G (hi G S) x = 2)
    (low : ∀ i ∈ lo G S, degIn G (lo G S) i = 2) : False :=
  no_mixture m tri fun _ h => .inr fun i a => (h.degree a).trans (low i (h.sub a))

/-- What is still needed for the two numerical bounds. Under the high
triangle hypothesis we can require a component outside the two families.
If the low graph consists of edges and cycles, the loss must reach twelve. -/
def Remaining : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V), Core G S → 5 < S.card → FiveAcross G S →
    ((∀ x ∈ hi G S, degIn G (hi G S) x = 2) →
      (∃ D, Component G (lo G S) D ∧ ¬ SimplePiece G D) ∧
      ((∀ D, Component G (lo G S) D → Piece G D) →
        12 ≤ ∑ d : Row G (lo G S), lost G (hi G S) d.val)) →
    Bounds G S

theorem book_of_remaining (h : Remaining) (k : ℕ) (hk : 9 ≤ k) : Bridge.BKat k := by
  apply book_of_reduced _ k hk
  intro V ft eq G adj S m big five
  apply h V G S m big five
  intro tri
  constructor
  · by_contra! no
    exact no_mixture m tri no
  intro pieces
  by_contra! small
  apply m.crit.bad
  refine colour_contacts (L := lo G S) Subset.rfl (fun x a => (tri x a).le)
    (fun x a y b z d => m.cluster x y z (high m a) (high m b) (high m d)) ?_ pieces
    (Nat.le_of_lt_succ small)
  intro x a
  have u := part (G := G) (S := S) x
  rw [tri x a,(high m a).2] at u
  omega

end ThreeEdges.Arrows
