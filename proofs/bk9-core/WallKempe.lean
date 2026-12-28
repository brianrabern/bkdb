import VetoTurn

/-! A one-row recoloring has a Kempe realization. -/
namespace Reopen.Door
open Finset Function Joint Relation
open scoped Classical
variable {W Q : Type} {B : Net W Q} {f g h : State W} {q r : Q}
  {x y z : W} {s t : Slot} {i j a b c d : C}

def SplitAt (B : Net W Q) (f g : State W) (q : Q) :=
  ¬ ∃ π, Legal (view B f q) π ∧ Legal (view B g q) π

theorem SplitAt.contact (u : SplitAt B f g q) (l : Live B f)
    (ch : Change f g y) : Meets B q y := by
  obtain ⟨π,p⟩ := l q
  by_contra miss
  exact u ⟨π,p,p.1,fun v => by
    change g (B q v) ≠ _
    rw [ch _ (fun e => miss ⟨v,e⟩)]
    exact p.2 v⟩

theorem SplitAt.rev (u : SplitAt B f g q) : SplitAt B g f q :=
  fun ⟨π,p,k⟩ => u ⟨π,k,p⟩

theorem SplitAt.pin (u : SplitAt B f g q) (S : Simple B)
    (ch : Change f g (B q t)) (gb : g (B q t) = some b)
    {π} (p : Legal (view B f q) π) : π t.1 = b := by
  by_contra n
  exact u ⟨π,p,still S p ch (by simp [gb,Ne.symm n])⟩

theorem SplitAt.fixed (u : SplitAt B f g q) (S : Simple B)
    (ch : Change f g (B q t)) (gb : g (B q t) = some b) :
    ¬Mobile (view B f q) t.1 := by
  rintro ⟨π,σ,p,k,n⟩
  exact n ((u.pin S ch gb p).trans (u.pin S ch gb k).symm)

theorem acrossFixed (u : SplitAt B f g q) (S : Simple B)
    (ch : Change f g (B q t)) (gb : g (B q t) = some b)
    {σ} (k : Legal (view B g q) σ) (e : σ j = b) :
    ¬Mobile (view B f q) j := by
  intro mov
  have ne : j ≠ t.1 := fun h => k.2 t (by simp [view,gb,← h,e])
  have ⟨π,ρ,o,_,_⟩ := mov
  obtain ⟨v,d⟩ := covers o (u.fixed S ch gb) mov
  have off : B q (j,v) ≠ B q t := (S q).ne (fun h => ne (congrArg Prod.fst h))
  exact k.2 (j,v) ((ch _ off).trans (d.trans (congrArg some ((u.pin S ch gb o).trans e.symm))))

theorem twoEntries {w : Bool → Option C} (ne : a ≠ b)
    (ha : ∃ v, w v = some a) (hb : ∃ v, w v = some b) (e : Bool) :
    w e = some a ∨ w e = some b := by
  obtain ⟨v,hv⟩ := ha
  obtain ⟨z,hz⟩ := hb
  have vz : v ≠ z := by rintro rfl; exact ne (Option.some.inj (hv.symm.trans hz))
  rcases (by decide : ∀ v z e : Bool, v ≠ z → e = v ∨ e = z) v z e vz with rfl | rfl
  · exact .inl hv
  exact .inr hz

/-- The port carrying a before the edit carries b afterwards. -/
theorem samePair (u : SplitAt B f g q) (S : Simple B)
    (ch : Change f g (B q t)) (fa : f (B q t) = some a) (gb : g (B q t) = some b)
    {π σ} (p : Legal (view B f q) π) (k : Legal (view B g q) σ)
    (ja : π j = a) : σ j = b := by
  have rev : Change g f (B q t) := fun w n => (ch w n).symm
  have tb := u.pin S ch gb p
  have ta := u.rev.pin S rev fa k
  have ne : a ≠ b := fun h => p.2 t (by simp [view,fa,tb,h])
  obtain ⟨l,lb⟩ := Finite.surjective_of_injective k.1 b
  have lt : l ≠ t.1 := fun h => ne (ta.symm.trans (h ▸ lb))
  have jt : j ≠ t.1 := fun h => ne (ja.symm.trans (h.symm ▸ tb))
  have fixed := acrossFixed u S ch gb k lb
  have fixed' := acrossFixed u.rev S rev fa p ja
  obtain ⟨m,_,out⟩ := exists_mem_notMem_of_card_lt_card
    (show #({t.1,j,l} : Finset C) < #(univ : Finset C) by
      have := card_insert_le t.1 ({j,l} : Finset C)
      have := card_insert_le j ({l} : Finset C)
      rw [card_univ,Fintype.card_fin]; simp only [card_singleton] at *; omega)
  simp only [mem_insert,mem_singleton,not_or] at out
  have old := thirdMoves (t := (l,false)) p (u.fixed S ch gb) fixed
    (Ne.symm lt) out.1 out.2.2
  have new := thirdMoves (t := (j,false)) k (u.rev.fixed S rev fa) fixed'
    (Ne.symm jt) out.1 out.2.1
  have first := covers p (u.fixed S ch gb) old
  have second := covers k (u.rev.fixed S rev fa) new
  rw [tb] at first
  rw [ta] at second
  obtain ⟨v,hv⟩ := second
  have diff : B q (m,v) ≠ B q t := (S q).ne (fun e => out.1 (congrArg Prod.fst e))
  obtain ⟨z,hz⟩ := covers p fixed old
  have h := twoEntries (w := fun e => f (B q (m,e))) ne
    ⟨v,(ch _ diff).symm.trans hv⟩ first z
  rcases h with ha|hb
  · have e := p.1 ((Option.some.inj (hz.symm.trans ha)).trans ja.symm)
    exact e ▸ lb
  exact (lt (p.1 ((Option.some.inj (hz.symm.trans hb)).trans tb.symm))).elim

theorem kempeLocal (u : SplitAt B f g q) (S : Simple B)
    (ch : Change f g (B q t)) (fa : f (B q t) = some a) (gb : g (B q t) = some b)
    (live : Live B g) {π} (p : Legal (view B f q) π) :
    Legal (view B g q) (Equiv.swap a b ∘ π) := by
  obtain ⟨σ,k⟩ := live q
  have ta := u.rev.pin S (fun w d => (ch w d).symm) fa k
  have tb := u.pin S ch gb p
  refine ⟨(Equiv.swap a b).injective.comp p.1,fun v => ?_⟩
  rw [comp_apply]
  by_cases va : π v.1 = a
  · rw [va,Equiv.swap_apply_left,← samePair u S ch fa gb p k va]; exact k.2 v
  by_cases vb : π v.1 = b
  · have e := p.1 (vb.trans tb.symm)
    rw [vb,Equiv.swap_apply_right,← ta,← e]; exact k.2 v
  rw [Equiv.swap_apply_of_ne_of_ne va vb]
  have off : B q v ≠ B q t := fun h => vb ((congrArg π (congrArg Prod.fst (S q h))).trans tb)
  change g (B q v) ≠ _
  rw [ch _ off]; exact p.2 v

/-- The only low of the two colors meeting the two exchanged
vertices is the row being edited. -/
theorem isolated (ch : Change f g y)
    {π} (p : Legal (view B f q) π) (k : Legal (view B g q) (Equiv.swap a b ∘ π))
    (port : π s.1 = a ∨ π s.1 = b)
    (low : f (B q s) = some a ∨ f (B q s) = some b) : B q s = y := by
  by_contra ne
  have h := p.2 s
  have j := k.2 s
  simp only [view,comp_apply,ch _ ne] at h j
  rcases port with e|e <;> simp [e] at h j <;> tauto

variable [Fintype W]

/-- Choose the unchanged cliques first. Then a single ordinary
Kempe exchange realizes the edit, even under the width-one rules. -/
theorem kempeStep (S : Simple B) (l : Live B f) (k : Live B g)
    (ch : Change f g y) (fa : f y = some a) (gb : g y = some b)
    (small : #(holes f) ≤ 1) :
    ∃ p u, Fits B 1 p f ∧ Fits B 1 u g ∧ High B 1 p u ∧
      (∀ q, SplitAt B f g q → u q = Equiv.swap a b ∘ p q ∧
        ∃ t, B q t = y ∧ p q t.1 = b ∧
          ∀ s : Slot, (p q s.1 = a ∨ p q s.1 = b) →
            (f (B q s) = some a ∨ f (B q s) = some b) → B q s = y) ∧
      ∀ q, ¬SplitAt B f g q → u q = p q ∧
        ∀ t : Slot, B q t = y → p q t.1 ≠ b := by
  have choice (q) : ∃ π, Legal (view B f q) π ∧
      (¬SplitAt B f g q → Legal (view B g q) π) := by
    by_cases d : SplitAt B f g q
    · obtain ⟨π,hp⟩ := l q
      exact ⟨π,hp,fun n => (n d).elim⟩
    obtain ⟨π,hp,hk⟩ := not_not.mp d
    exact ⟨π,hp,fun _ => hk⟩
  choose p hp hk using choice
  let u := fun q => if SplitAt B f g q then Equiv.swap a b ∘ p q else p q
  have good (q) : Legal (view B g q) (u q) := by
    unfold u; split
    · next d =>
      obtain ⟨t,rfl⟩ := d.contact l ch
      exact kempeLocal d S ch fa gb k (hp q)
    exact hk q (by assumption)
  have eq : holes g = holes f := by
    ext w
    by_cases d : w = y
    · simp [holes,d,fa,gb]
    simp [holes,ch _ d]
  have F : Fits B 1 p f := ⟨fun q => (hp q).1,small,by
    rintro _ c e q s rfl h
    exact (hp q).2 s (e.trans (congrArg some h))⟩
  have G : Fits B 1 u g := ⟨fun q => (good q).1,by rwa [eq],by
    rintro _ c e q s rfl h
    exact (good q).2 s (e.trans (congrArg some h))⟩
  refine ⟨p,u,F,G,⟨F.node,G.node,?_,.inr ⟨y,?_⟩⟩,?_,?_⟩
  · have sub : bad B p u ⊆ insert y (holes f) := by
      intro w m
      by_contra n
      simp only [mem_insert,holes,mem_filter,mem_univ,true_and,not_or] at n
      obtain ⟨c,v⟩ := Option.ne_none_iff_exists'.mp n.2
      exact (mem_filter.mp m).2 ⟨c,F.ok _ _ v,G.ok _ _ ((ch _ n.1).trans v)⟩
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by omega))
  · intro q miss
    exact (ite_eq_right (fun d : SplitAt B f g q => miss (d.contact l ch))).symm
  · intro q d
    obtain ⟨t,rfl⟩ := d.contact l ch
    exact ⟨ite_eq_left d,t,rfl,d.pin S ch gb (hp q),fun _ h v =>
      isolated ch (hp q) (kempeLocal d S ch fa gb k (hp q)) h v⟩
  intro q n
  refine ⟨ite_eq_right n,?_⟩
  rintro t rfl e
  exact (hk q n).2 t (by simp [view,gb,e])

omit [Fintype W] in
theorem splitVeto (S : Simple B) (l : Live B f) (k : Live B g)
    (ch : Change f g y) (diff : g y ≠ f y) (xy : x ≠ y) (val : f x = some c)
    (before : ¬Accept B f q x a) (after : ¬Accept B g q x b) (ne : a ≠ b) :
    SplitAt B f g q := by
  obtain ⟨s,rfl⟩ : Meets B q x :=
    Classical.byContradiction fun miss => before (away l miss a)
  have old := changedHard S l k ch diff xy val before after ne
  have new := changedHard S k l (fun w n => (ch w n).symm) (Ne.symm diff) xy
    ((ch _ xy).trans val) after before (Ne.symm ne)
  rintro ⟨π,p,u⟩
  exact ne ((vetoPin S p before old).symm.trans (vetoPin S u after new))

end Reopen.Door
