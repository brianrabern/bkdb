import AgreementTrim
import TriRoots

/-! If each used clique has at least three incidences then all have
exactly three. Add a vertex for each triple and use Brooks. -/
namespace BK9.V3.Agreement.Triples
open Finset SimpleGraph GallaiForest
open scoped Classical
variable {V I : Type} [DecidableEq V] [DecidableEq I]
  {q : V → I} {r : I → Finset V} {A : Finset I} {i j k : I}
  {W B C : Finset V} {x y u v : V} {c : V → ℕ}

open Reopen.Door.Clear.Tri.Signed

def bucket (q : V → I) (A : Finset I) (r : I → Finset V) (i : I) :=
  (A.sigma r).filter fun p => q p.2 = i

omit [DecidableEq V] in
@[simp] theorem mem_bucket : (⟨j,x⟩ : Σ _ : I, V) ∈ bucket q A r i ↔
    j ∈ A ∧ x ∈ r j ∧ q x = i := by simp [bucket,and_assoc]

def used (q : V → I) (A : Finset I) (r : I → Finset V) :=
  (A.biUnion r).image q

theorem System.tight (p : System q W A r)
    (dense : ∀ i ∈ used q A r, 3 ≤ (bucket q A r i).card) :
    ∀ i ∈ used q A r, (bucket q A r i).card ≤ 3 := by
  have sub : A ⊆ used q A r := by
    intro i m
    obtain ⟨x,n,e⟩ := p.own _ m
    exact mem_image.mpr ⟨x,mem_biUnion.mpr ⟨i,m,n⟩,e⟩
  have total : ∑ i ∈ used q A r, #(bucket q A r i) = A.card * 3 := by
    unfold bucket
    rw [← card_eq_sum_card_fiberwise (f := fun z : Σ _ : I, V => q z.2) (by
      intro z m
      obtain ⟨l,t⟩ := mem_sigma.mp m
      exact mem_image.mpr ⟨z.2,mem_biUnion.mpr ⟨z.1,l,t⟩,rfl⟩)]
    rw [card_sigma,sum_const_nat p.size]
  intro i m
  by_contra! big
  have h := sum_lt_sum dense ⟨i,m,big⟩
  rw [total,sum_const,smul_eq_mul] at h
  have := card_le_card sub
  omega

def shiftAt (q : V → I) (c : V → ℕ) (x : V) (k : ℕ) (v : V) :=
  if q v = q x then Equiv.swap (c x) k (c v) else c v

variable {a : ℕ}

omit [DecidableEq V] in
theorem move (hc : Proper q W c) (m : x ∈ W) (b : a < 4) :
    Proper q W (shiftAt q c x a) := by
  constructor
  · intro j n
    unfold shiftAt
    split
    · by_cases e : c j = c x
      · rw [e,Equiv.swap_apply_left]; exact b
      by_cases f : c j = a
      · rw [f,Equiv.swap_apply_right]; exact hc.1 _ m
      rw [Equiv.swap_apply_of_ne_of_ne e f]
      exact hc.1 _ n
    exact hc.1 _ n
  intro u l v r' eq t
  unfold shiftAt at t
  rw [eq] at t
  split at t
  · exact hc.2 _ l _ r' eq ((Equiv.swap _ _).injective t)
  exact hc.2 _ l _ r' eq t

omit [DecidableEq V] in
@[simp] theorem moveSelf : shiftAt q c x a x = a := by simp [shiftAt]

omit [DecidableEq V] in
theorem moveFix (hc : Proper q W c) (m : x ∈ W) (n : y ∈ W)
    (d : y ≠ x) (e : c y ≠ a) : shiftAt q c x a y = c y := by
  unfold shiftAt
  split
  next h => exact Equiv.swap_apply_of_ne_of_ne (fun g => d (hc.2 _ n _ m h g)) e
  rfl

theorem complete (base : Proper q W c) {g : V → ℕ} (sub : B ⊆ W)
    (partialCol : Proper q B g) : ∃ f, Proper q W f ∧ ∀ v ∈ B, f v = g v := by
  induction B using Finset.induction_on with
  | empty => exact ⟨c,base,by simp⟩
  | @insert v B out ih =>
    have u := insert_subset_iff.mp sub
    have ins {j} (l : j ∈ B) : j ∈ insert v B := mem_insert.mpr (.inr l)
    obtain ⟨f,hf,k⟩ := ih u.2 ⟨fun _ n => partialCol.1 _ (ins n),
      fun _ m _ n => partialCol.2 _ (ins m) _ (ins n)⟩
    have z := mem_insert_self v B
    refine ⟨_,move hf u.1 (partialCol.1 _ z),?_⟩
    intro w n
    rcases mem_insert.mp n with rfl|l
    · exact moveSelf
    by_cases e : q w = q v
    · have ne : w ≠ v := fun eq => out (eq ▸ l)
      exact (moveFix hf u.1 (u.2 l) ne (fun b =>
        ne (partialCol.2 _ n _ z e ((k w l).symm.trans b)))).trans (k w l)
    simpa [shiftAt,e] using k w l

def graph (q : V → I) (r : I → Finset V) : SimpleGraph (V ⊕ I) where
  Adj
    | .inl x, .inl y => q x = q y ∧ x ≠ y
    | .inl x, .inr j => x ∈ r j
    | .inr j, .inl x => x ∈ r j
    | .inr _, .inr _ => False
  symm := by constructor; intro a b; cases a <;> cases b <;> simp [eq_comm]
  loopless := by constructor; intro a; cases a <;> simp

def board (A : Finset I) (r : I → Finset V) : Finset (V ⊕ I) :=
  ((A.biUnion r).image Sum.inl) ∪ (A.image Sum.inr)

@[simp] theorem port : Sum.inl x ∈ board A r ↔ x ∈ A.biUnion r := by simp [board]
@[simp] theorem row : Sum.inr i ∈ board A r ↔ i ∈ A := by simp [board]


theorem System.cubic (p : System q W A r) (base : Proper q W c)
    (dense : ∀ i ∈ used q A r, 3 ≤ (bucket q A r i).card) :
    ∃ f, Proper q W f ∧ ∀ i ∈ A, ¬ Set.InjOn f ↑(r i) := by
  let G := graph q r
  let U := board A r
  have small {x} (m : x ∈ A.biUnion r) : (bucket q A r (q x)).card ≤ 3 :=
    p.tight dense _ (mem_image_of_mem q m)
  have deg (z) (n : z ∈ U) : degIn G U z ≤ 3 := by
    cases z with
    | inl x =>
      let out (e : Σ _ : I, V) : V ⊕ I := if e.2 = x then .inr e.1 else .inl e.2
      apply le_trans _ (small (port.mp n))
      apply le_trans _ (card_image_le (f := out))
      apply card_le_card
      intro w a
      obtain ⟨l,e⟩ := mem_anchors.mp a
      cases w with
      | inl y =>
        change q x = q y ∧ x ≠ y at e
        obtain ⟨j,t,b⟩ := mem_biUnion.mp (port.mp l)
        exact mem_image.mpr ⟨⟨j,y⟩,mem_bucket.mpr ⟨t,b,e.1.symm⟩,by simp [out,e.2.symm]⟩
      | inr i => exact mem_image.mpr ⟨⟨i,x⟩,mem_bucket.mpr ⟨row.mp l,e,rfl⟩,by simp [out]⟩
    | inr i =>
      have sub : anchors G U (.inr i) ⊆ (r i).image Sum.inl := by
        intro w m
        have e := (mem_anchors.mp m).2
        cases w with
        | inl y => exact mem_image_of_mem _ (show y ∈ r i from e)
        | inr j => exact False.elim e
      exact (card_le_card sub).trans (card_image_le.trans (p.size _ (row.mp n)).le)
  have free (S : Finset (V ⊕ I)) (s : S ⊆ U) (h : G.IsNClique 4 S) : False := by
    have cl {a b} (m : a ∈ S) (n : b ∈ S) (ne : a ≠ b) := h.1 m n ne
    by_cases ex : ∃ i, Sum.inr i ∈ S
    · obtain ⟨i,m⟩ := ex
      have mi := row.mp (s m)
      have sub : S.erase (.inr i) ⊆ (r i).image Sum.inl := by
        intro w l
        obtain ⟨n,k⟩ := mem_erase.mp l
        have e := cl k m n
        cases w with
        | inl y => exact mem_image_of_mem _ (show y ∈ r i from e)
        | inr j => exact False.elim e
      have eq := eq_of_subset_of_card_le sub (card_image_le.trans
        (by rw [p.size _ mi,card_erase_of_mem m,h.2]))
      have inc {x} (l : x ∈ r i) : Sum.inl x ∈ S :=
        (mem_erase.mp (eq.symm ▸ mem_image_of_mem Sum.inl l : Sum.inl x ∈ S.erase (.inr i))).2
      obtain ⟨x,a,y,b,d⟩ := p.mix _ mi
      have e : q x = q y ∧ x ≠ y := cl (inc a) (inc b)
        (fun l => d (congrArg q (Sum.inl.inj l)))
      exact d e.1
    push Not at ex
    obtain ⟨z,n⟩ := card_pos.mp (show 0 < S.card by rw [h.2]; decide)
    cases z with
    | inr i => exact ex i n
    | inl x =>
      let out (e : Σ _ : I, V) : V ⊕ I := .inl e.2
      have sub : S ⊆ (bucket q A r (q x)).image out := by
        intro w l
        cases w with
        | inr i => exact (ex i l).elim
        | inl y =>
          obtain ⟨j,t,b⟩ := mem_biUnion.mp (port.mp (s l))
          have e : q y = q x := by
            by_cases k : y = x
            · exact congrArg q k
            exact (show q y = q x ∧ y ≠ x from cl l n (fun v => k (Sum.inl.inj v))).1
          exact mem_image.mpr ⟨⟨j,y⟩,mem_bucket.mpr ⟨t,b,e⟩,rfl⟩
      have le := (card_le_card sub).trans (card_image_le.trans (small (port.mp (s n))))
      rw [h.2] at le
      omega
  obtain ⟨g,b,k⟩ := subcubic deg free
  have sub : A.biUnion r ⊆ W := biUnion_subset_iff_forall_subset.mpr p.sub
  have good : Proper q (A.biUnion r) (fun x => g (.inl x)) := by
    refine ⟨fun _ a => (b _ (port.mpr a)).trans (by decide),?_⟩
    intro x a y l e same
    by_contra ne
    exact k _ (port.mpr a) _ (port.mpr l) (show q x = q y ∧ x ≠ y from ⟨e,ne⟩) same
  obtain ⟨f,hf,eq⟩ := complete base sub good
  refine ⟨f,hf,?_⟩
  intro i m inj
  have inc : (r i).image f ⊆ (range 3).erase (g (.inr i)) := by
    apply image_subset_iff.mpr
    intro x l
    have n := mem_biUnion.mpr (show ∃ j ∈ A, x ∈ r j from ⟨i,m,l⟩)
    rw [eq _ n]
    exact mem_erase.mpr ⟨k _ (port.mpr n) _ (row.mpr m) l,mem_range.mpr (b _ (port.mpr n))⟩
  have le := card_le_card inc
  rw [card_image_of_injOn inj,p.size _ m,card_erase_of_mem (mem_range.mpr (b _ (row.mpr m))),
    card_range] at le
  omega

end BK9.V3.Agreement.Triples
