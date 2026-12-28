import TriTiles

/-! Simultaneous exchanges at degree-list obstructions. -/
namespace Reopen.Door.Clear.Tri.Signed.Binary
open SimpleGraph Finset Function BK9 BK9.GallaiForest
open scoped Classical
variable {V I : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {U A B : Finset V} {x y z v : V} {w : V → ℤ}
  {L M : V → Finset ℕ} {c d : ℕ}

def pop (s : Finset ℕ) (c d : ℕ) : ℕ := (if c ∈ s then 1 else 0) + (if d ∈ s then 1 else 0)

def Bad (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (L : V → Finset ℕ) :=
  (∀ x ∈ U, degIn G U x ≤ #(L x)) ∧ ¬ListCol G U L

omit [Fintype V] in
theorem Bad.side (b : Bad G U L) (P : SplitAt G U A B v) (conn : ConnOn G U) :
    Bad G A (restrictAt G A L v) :=
  ⟨(exactSplit P conn b.1 b.2).2,fails P.mem⟩

omit [Fintype V] in
theorem Bad.split (b : Bad G U L) (P : SplitAt G U A B v) (conn : ConnOn G U) (c d : ℕ) :
    pop (L v) c d = pop (restrictAt G A L v v) c d + pop (restrictAt G B L v v) c d := by
  have h := Finset.disjoint_left.mp (exactSplit P conn b.1 b.2).1
  simp only [restrictAt,update_self,pop,← partition P b.2,mem_union]
  split_ifs <;> grind

omit [Fintype V] [DecidableEq V] in
theorem Bad.empty (b : Bad G {x} L) : L x = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro t h
  apply b.2
  refine ⟨fun _ => t,by simpa using h,?_⟩
  intro i hi j hj e
  exact (e.ne ((mem_singleton.mp hi).trans (mem_singleton.mp hj).symm)).elim

def Determines (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (c d : ℕ) :=
  ∀ {L M : V → Finset ℕ}, Bad G U L → Bad G U M → ∀ v ∈ U,
    (∀ x ∈ U, x ≠ v → pop (L x) c d = pop (M x) c d) → pop (L v) c d = pop (M v) c d

omit [Fintype V] in
theorem transfer (P : SplitAt G U A B z) (conn : ConnOn G U)
    (l : Determines G A c d) (r : Determines G B c d)
    (a : Bad G U L) (b : Bad G U M) (m : v ∈ A)
    (e : ∀ x ∈ U, x ≠ v → pop (L x) c d = pop (M x) c d) :
    pop (L v) c d = pop (M v) c d := by
  have br := r (a.side P.rev conn) (b.side P.rev conn) z P.rev.mem (by
    intro x mx h
    have n : x ≠ v := by
      rintro rfl
      have t := mem_inter.mpr ⟨m,mx⟩
      rw [P.meet,mem_singleton] at t
      exact h t
    simpa only [restrictAt,update_of_ne h] using e x (P.rev.sub mx) n)
  have al := l (a.side P conn) (b.side P conn) v m (by
    intro x mx h
    by_cases g : x = z
    · subst x
      have u := e z (P.sub mx) h
      rw [a.split P conn,b.split P conn,br] at u
      exact Nat.add_right_cancel u
    simpa only [restrictAt,update_of_ne g] using e x (P.sub mx) h)
  by_cases g : v = z
  · subst v
    rw [a.split P conn,b.split P conn,al,br]
  simpa only [restrictAt,update_of_ne g] using al

omit [Fintype V] in
theorem pin (t : Balanced G w U) (c d : ℕ) : Determines G U c d := by
  induction t with
  | point x =>
    intro L M a b v m _
    rw [mem_singleton.mp m,a.empty,b.empty]
  | @block U ne t _ =>
    intro L M a b v m e
    by_cases h : 1 < #U
    · obtain ⟨x,mx,n⟩ := exists_mem_ne h v
      obtain ⟨S,s⟩ := lists_equal t ne a.1 a.2
      obtain ⟨T,u⟩ := lists_equal t ne b.1 b.2
      rw [(s _ m).1,(u _ m).1,← (s _ mx).1,← (u _ mx).1]
      exact e _ mx n
    have f : U = {v} := eq_of_subset_of_card_le (singleton_subset_iff.mpr m)
      (by simpa using Nat.le_of_not_gt h) |>.symm
    subst U
    rw [a.empty,b.empty]
  | @cut U A B z P l r i j =>
    intro L M a b v m e
    have cn := (Balanced.cut P l r).conn
    rw [← P.join] at m
    rcases mem_union.mp m with m|m
    · exact transfer P cn i j a b m e
    · exact transfer P.rev cn j i a b m e

/-- A rule on binary columns, unchanged by renaming the two values. -/
structure Rule (I : Type) where
  take : (I → Prop) → Prop
  all : take (fun _ => True)
  dual : ∀ f, take (fun i => ¬ f i) ↔ ¬ take f

variable (R : Rule I)

theorem Rule.congr {p q : I → Prop} (h : ∀ i, p i ↔ q i) : R.take p ↔ R.take q :=
  by rw [funext fun i => propext (h i)]

theorem Rule.some {p : I → Prop} (a : R.take p) : ∃ i, p i := by
  by_contra! e
  exact (R.dual (fun _ => True)).mp
    ((R.congr fun i => iff_of_false (e i) (fun h => h trivial)).mp a) R.all

theorem Rule.agree {p q : I → Prop} (a : R.take p) (b : R.take q) :
    ∃ i, p i ↔ q i := by
  by_contra! h
  exact (R.dual p).mp ((R.congr fun i => show q i ↔ ¬p i by specialize h i; tauto).mp b) a

/-- A color shared out at a cut vertex can change sides only if
its mate changes sides too. The two decisions are complementary. -/
theorem shareRule {S T : I → Finset ℕ}
    (sep : ∀ i, Disjoint (S i) (T i))
    (l : ∀ i j, pop (S i) c d = pop (S j) c d)
    (r : ∀ i j, pop (T i) c d = pop (T j) c d)
    (h : R.take (fun i => c ∈ S i ∨ c ∈ T i)) :
    R.take (fun i => c ∈ S i) ∨ R.take (fun i => c ∈ T i) := by
  by_cases a : ∃ i, c ∈ S i
  · obtain ⟨i,hi⟩ := a
    by_cases b : ∃ j, c ∈ T j
    · obtain ⟨j,hj⟩ := b
      have e (k : I) : c ∈ T k ↔ c ∉ S k := by
        have f := l i k
        have g := r j k
        have u := Finset.disjoint_left.mp (sep k)
        unfold pop at f g
        split_ifs at f g <;> grind
      rw [R.congr e,R.dual]
      exact Classical.em _
    push Not at b
    exact .inl ((R.congr fun i => or_iff_left (b i)).mp h)
  push Not at a
  exact .inr ((R.congr fun i => or_iff_right (a i)).mp h)

variable {τ : ℕ → ℕ} {D : I → V → Finset ℕ}

def Fixed (τ : ℕ → ℕ) (U : Finset V) (D : I → V → Finset ℕ) :=
  ∀ x ∈ U, ∀ c i j, pop (D i x) c (τ c) = pop (D j x) c (τ c)

omit [Fintype V] in
theorem sideFixed (P : SplitAt G U A B v) (conn : ConnOn G U) (t : Balanced G w A)
    (a : ∀ i, Bad G U (D i)) (e : Fixed τ U D) :
    Fixed τ A (fun i => restrictAt G A (D i) v) := by
  intro x m c i j
  have g (y) (my : y ∈ A) (h : y ≠ v) :
      pop (restrictAt G A (D i) v y) c (τ c) = pop (restrictAt G A (D j) v y) c (τ c) := by
    simpa only [restrictAt,update_of_ne h] using e y (P.sub my) c i j
  by_cases d : x = v
  · subst x
    exact pin t c (τ c) ((a i).side P conn) ((a j).side P conn) v m g
  exact g x m d

def send (τ : ℕ → ℕ) (S : Finset ℕ) (c : ℕ) := if c ∈ S then c else τ c

theorem returnColor {S : I → Finset ℕ} (e : ∀ i j, pop (S i) c (τ c) = pop (S j) c (τ c))
    (h : R.take (fun i => c ∈ S i)) (j : I) : send τ (S j) c ∈ S j := by
  obtain ⟨i,hi⟩ := R.some h
  have f := e i j
  unfold send pop at *
  split_ifs at * <;> grind

theorem returnInj {S : I → Finset ℕ} (p : Involutive τ)
    (e : ∀ c i j, pop (S i) c (τ c) = pop (S j) c (τ c))
    (hc : R.take (fun i => c ∈ S i)) (hd : R.take (fun i => d ∈ S i)) (j : I)
    (h : send τ (S j) c = send τ (S j) d) : c = d := by
  obtain ⟨i,hi⟩ := R.agree hc hd
  have f := e c i j
  have g := e d i j
  have pc := p c
  have pd := p d
  unfold send at h
  unfold pop at f g
  split_ifs at h f g <;> grind

omit [Fintype V] in
theorem recombine (p : Involutive τ) (t : Balanced G w U)
    (b : ∀ i, Bad G U (D i)) (e : Fixed τ U D)
    (f : V → ℕ) (proper : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → f x ≠ f y)
    (ok : ∀ x ∈ U, R.take (fun i => f x ∈ D i x)) : False := by
  induction t generalizing D with
  | point x =>
    obtain ⟨i,hi⟩ := R.some (ok x (mem_singleton_self _))
    rw [(b i).empty] at hi
    exact notMem_empty _ hi
  | @block U ne t _ =>
    obtain ⟨v,m⟩ := ne
    obtain ⟨j,_⟩ := R.some R.all
    have eq (x) (mx : x ∈ U) (i) : D i x = D i v := by
      obtain ⟨S,u⟩ := lists_equal t ⟨v,m⟩ (b i).1 (b i).2
      exact (u _ mx).1.trans (u _ m).1.symm
    have q (x) (mx : x ∈ U) : R.take (fun i => f x ∈ D i v) :=
      (R.congr (fun i => by rw [eq x mx i])).mp (ok x mx)
    apply (b j).2
    refine ⟨fun x => send τ (D j v) (f x),?_,?_⟩
    · intro x mx
      rw [eq x mx j]
      exact returnColor R (S := fun i => D i v) (e v m _) (q x mx) j
    intro x mx y my a h
    exact proper x mx y my a (returnInj R (S := fun i => D i v) p (e v m) (q x mx) (q y my) j h)
  | @cut U A B v P l r i j =>
    have cn := (Balanced.cut P l r).conn
    have u := sideFixed P cn l b e
    have z := sideFixed P.rev cn r b e
    have o := ok v (P.sub P.mem)
    have h := shareRule R (S := fun k => restrictAt G A (D k) v v)
      (T := fun k => restrictAt G B (D k) v v)
      (fun k => by simpa only [restrictAt,update_self] using (exactSplit P cn (b k).1 (b k).2).1)
      (u v P.mem (f v)) (z v P.rev.mem (f v))
      ((R.congr (fun k => by simp only [restrictAt,update_self,← mem_union,partition P (b k).2])).mp o)
    rcases h with h|h
    · apply i (fun k => (b k).side P cn) u (fun x a y d => proper x (P.sub a) y (P.sub d))
      intro x m
      by_cases n : x = v
      · subst x; exact h
      simpa only [restrictAt,update_of_ne n] using ok _ (P.sub m)
    · apply j (fun k => (b k).side P.rev cn) z (fun x a y d => proper x (P.rev.sub a) y (P.rev.sub d))
      intro x m
      by_cases n : x = v
      · subst x; exact h
      simpa only [restrictAt,update_of_ne n] using ok _ (P.rev.sub m)

/-- Extend pairwise compatible requests to a self-dual binary rule. -/
theorem extendRule {J : Type} (i₀ : I) (P : J → I → Prop)
    (h : ∀ x y, ∃ i, P x i ∧ P y i) : ∃ R : Rule I, ∀ x, R.take (P x) := by
  let pos (f : I → Prop) := ∃ x, f = P x
  let t (f : I → Prop) := pos f ∨ (f i₀ ∧ ¬pos (fun i => ¬f i))
  have dual (f : I → Prop) : t (fun i => ¬f i) ↔ ¬ t f := by
    have n : pos f → ¬pos (fun i => ¬f i) := by
      rintro ⟨x,rfl⟩ ⟨y,e⟩
      obtain ⟨i,a,b⟩ := h x y
      exact (show ¬ P x i by rw [← e] at b; exact b) a
    have d : (fun i => ¬¬f i) = f := by ext; simp
    unfold t
    rw [d]
    tauto
  have a : t (fun _ => True) := by
    right
    refine ⟨trivial,?_⟩
    rintro ⟨x,e⟩
    obtain ⟨i,b,_⟩ := h x x
    rw [← e] at b
    exact b trivial
  exact ⟨⟨t,a,dual⟩,fun x => Or.inl ⟨x,rfl⟩⟩

omit [Fintype V] [DecidableEq V] in
theorem pairPop (p : Involutive τ) {H : Finset V} {f g : V → ℕ}
    (a : Set.InjOn f ↑H) (b : Set.InjOn g ↑H)
    (e : ∀ y ∈ H, f y = g y ∨ f y = τ (g y)) (c : ℕ) :
    pop (H.image f) c (τ c) = pop (H.image g) c (τ c) := by
  have count (s : Finset ℕ) :
      pop s c (τ c) = ∑ x ∈ s, ((if x = c then 1 else 0) + (if x = τ c then 1 else 0) : ℕ) := by
    rw [sum_add_distrib]
    simp [pop]
  rw [count,count,sum_image a,sum_image b]
  apply sum_congr rfl
  intro y m
  rcases e y m with h|h
  · rw [h]
  simp only [h,p.injective.eq_iff,show τ (g y) = c ↔ g y = τ c from ⟨fun u => by
    rw [← u,p (g y)],fun u => by rw [u,p c]⟩,add_comm]

omit [Fintype V] [DecidableEq V] in
theorem avoid {H : Finset V} {f : I → V → ℕ} {g : V → ℕ}
    (p : Involutive τ) (e : ∀ i y, f i y = g y ∨ f i y = τ (g y))
    (b : Set.InjOn g ↑H)
    (h : ∀ y, R.take (fun i => f i y = g y))
    (n : c ∉ H.image g) : R.take (fun i => c ∉ H.image (f i)) := by
  have forced (i y) (m : y ∈ H) (d : f i y = c) : g y = τ c := by
    rcases e i y with u|u
    · exact (n (mem_image.mpr ⟨y,m,u.symm.trans d⟩)).elim
    rw [← d,u,p (g y)]
  by_cases o : ∃ i, c ∈ H.image (f i)
  · obtain ⟨j,m⟩ := o
    obtain ⟨y,my,d⟩ := mem_image.mp m
    have gy := forced j y my d
    apply (R.congr _).mp (h y)
    intro i
    constructor
    · intro t hi
      obtain ⟨z,mz,v⟩ := mem_image.mp hi
      have zy := b mz my ((forced i z mz v).trans gy.symm)
      subst z
      exact n (mem_image.mpr ⟨y,my,t.symm.trans v⟩)
    intro hn
    exact (e i y).resolve_right fun u => hn (mem_image.mpr ⟨y,my,by rw [u,gy,p c]⟩)
  push Not at o
  exact (R.congr fun i => iff_of_true trivial (o i)).mp R.all

/-- A list obtained by crossing off the colors of a set of contacts. -/
def leftOver (Q : Finset ℕ) (H : V → Finset V) (g : V → ℕ) (x : V) :=
  Q \ (H x).image g

omit [Fintype V] in
theorem pairwise (t : Balanced G w U) (ne : U.Nonempty) (p : Involutive τ)
    (Q : Finset ℕ) (H : V → Finset V) (f : I → V → ℕ) (g : V → ℕ)
    (cap : ∀ x ∈ U, degIn G U x + #(H x) ≤ #Q)
    (colors : ∀ i y, f i y ∈ Q)
    (bad : ∀ i, ¬ ListCol G U (leftOver Q H (f i)))
    (e : ∀ i y, f i y = g y ∨ f i y = τ (g y))
    (h : ∀ x y, ∃ i, f i x = g x ∧ f i y = g y) :
    ¬ ListCol G U (leftOver Q H g) := by
  obtain ⟨z,_⟩ := ne
  obtain ⟨i₀,_⟩ := h z z
  obtain ⟨T,u⟩ := extendRule i₀ (fun x i => f i x = g x) h
  let D := fun i => leftOver Q H (f i)
  have sz (i x) (m : x ∈ U) : degIn G U x ≤ #(D i x) := by
    have a := le_card_sdiff ((H x).image (f i)) Q
    have b := card_image_le (s := H x) (f := f i)
    have l := cap x m
    unfold D leftOver
    omega
  have inj (i x) (m : x ∈ U) : Set.InjOn (f i) ↑(H x) := by
    have c : #(D i x) ≤ degIn G U x :=
      le_of_not_gt fun r => bad i (listCol_of_surplus t.conn (sz i) m r)
    have a := le_card_sdiff ((H x).image (f i)) Q
    have b := card_image_le (s := H x) (f := f i)
    have l := cap x m
    unfold D leftOver at c
    exact card_image_iff.mp (by omega)
  have inj' (x) (m : x ∈ U) : Set.InjOn g ↑(H x) := by
    intro y my z mz d
    obtain ⟨i,r,s⟩ := h y z
    exact inj i x m my mz (r.trans (d.trans s.symm))
  have fx : Fixed τ U D := by
    intro x m c i j
    have eq := pairPop p (inj i x m) (inj j x m) (by
      intro y _
      rcases e i y with a|a <;> rcases e j y with b|b <;> rw [a,b] <;> simp [p (g y)]) c
    have add (k : I) : pop (D k x) c (τ c) + pop ((H x).image (f k)) c (τ c) = pop Q c (τ c) := by
      have sub : (H x).image (f k) ⊆ Q := by
        intro a ma
        obtain ⟨y,_,rfl⟩ := mem_image.mp ma
        exact colors k _
      simp only [D,leftOver,pop,mem_sdiff]
      split_ifs <;> grind
    have v := add i
    rw [eq,← add j] at v
    exact Nat.add_right_cancel v
  rintro ⟨a,l,r⟩
  apply recombine T p t (fun i => ⟨sz i,bad i⟩) fx a r
  intro x m
  obtain ⟨b,n⟩ := mem_sdiff.mp (l x m)
  exact (T.congr (fun i => (mem_sdiff.trans (and_iff_right b)).symm)).mp
    (avoid T p e (inj' x m) u n)

/-- Work only with boundary vertices. Even if a contact occurs at
several vertices, a single choice is made at that contact. -/
def touches (U : Finset V) (H : V → Finset V) (y : V) :=
  ∃ x ∈ U, y ∈ H x

omit [Fintype V] in
theorem twoContacts (t : Balanced G w U) (ne : U.Nonempty) (p : Involutive τ)
    (Q : Finset ℕ) (H : V → Finset V) (f : I → V → ℕ) (g : V → ℕ)
    (cap : ∀ x ∈ U, degIn G U x + #(H x) ≤ #Q)
    (colors : ∀ i y, f i y ∈ Q) (col : ∀ y, g y ∈ Q)
    (bad : ∀ i, ¬ ListCol G U (leftOver Q H (f i)))
    (e : ∀ i y, f i y = g y ∨ f i y = τ (g y))
    (good : ListCol G U (leftOver Q H g)) (j : I) (u : V) (hu : touches U H u) :
    ∃ x y, touches U H x ∧ touches U H y ∧ ∀ i, f i x = g x → f i y ≠ g y := by
  by_contra! none
  let F := fun i y => if touches U H y then f i y else g y
  have a (i) : ¬ListCol G U (leftOver Q H (F i)) := by
    rintro ⟨r,l,k⟩
    apply bad i
    refine ⟨r,fun x mx => ?_,k⟩
    have h : (H x).image (F i) = (H x).image (f i) :=
      image_congr fun y my => ite_eq_left (show touches U H y from ⟨x,mx,my⟩)
    simpa only [leftOver,h] using l x mx
  apply pairwise t ne p Q H F g cap _ a _ _ good
  · intro i y
    unfold F
    split
    · exact colors i y
    · exact col y
  · intro i y
    unfold F
    split
    · exact e i y
    · exact .inl rfl
  intro x y
  by_cases hx : touches U H x <;> by_cases hy : touches U H y
  · simpa only [F,hx,hy,ite_true] using none x y hx hy
  · obtain ⟨i,d,_⟩ := none x u hx hu
    exact ⟨i,by simp [F,hx,hy,d]⟩
  · obtain ⟨i,d,_⟩ := none y u hy hu
    exact ⟨i,by simp [F,hx,hy,d]⟩
  exact ⟨j,by simp [F,hx,hy]⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem rename (p : Involutive τ) {Q : Finset ℕ} (cl : ∀ c ∈ Q, τ c ∈ Q)
    {H : V → Finset V} {g : V → ℕ} (h : ¬ListCol G U (leftOver Q H g)) :
    ¬ListCol G U (leftOver Q H (τ ∘ g)) := by
  rintro ⟨a,l,r⟩
  apply h
  refine ⟨τ ∘ a,?_,fun x m y n e d => r x m y n e (p.injective d)⟩
  intro x m
  obtain ⟨k,z⟩ := mem_sdiff.mp (l x m)
  apply mem_sdiff.mpr
  refine ⟨cl _ k,?_⟩
  intro d
  obtain ⟨y,my,t⟩ := mem_image.mp d
  apply z
  exact mem_image.mpr ⟨y,my,by simp only [comp_apply] at t ⊢; rw [t,p (a x)]⟩

def shift (τ : ℕ → ℕ) (g : V → ℕ) (s : V → Bool) (x : V) :=
  if s x then τ (g x) else g x

omit [Fintype V] in
theorem protect (t : Balanced G w U) (ne : U.Nonempty) (p : Involutive τ)
    {Q : Finset ℕ} (cl : ∀ c ∈ Q, τ c ∈ Q) {H : V → Finset V} {g : V → ℕ}
    (cap : ∀ x ∈ U, degIn G U x + #(H x) ≤ #Q) (col : ∀ y, g y ∈ Q)
    (good : ListCol G U (leftOver Q H g)) :
    (∀ s, ListCol G U (leftOver Q H (shift τ g s))) ∨
    ∃ x y, touches U H x ∧ touches U H y ∧ x ≠ y ∧
      ∀ s : V → Bool, s x = s y → ListCol G U (leftOver Q H (shift τ g s)) := by
  by_cases all : ∀ s, ListCol G U (leftOver Q H (shift τ g s))
  · exact .inl all
  right
  push Not at all
  obtain ⟨s,hs⟩ := all
  have contact : ∃ u, touches U H u := by
    by_contra! no
    apply hs
    obtain ⟨a,l,k⟩ := good
    refine ⟨a,fun x m => ?_,k⟩
    have e : H x = ∅ := eq_empty_iff_forall_notMem.mpr fun y n => no y ⟨x,m,n⟩
    simpa [leftOver,e] using l x m
  obtain ⟨u,hu⟩ := contact
  let J := {s : V → Bool // ¬ListCol G U (leftOver Q H (shift τ g s))}
  let f := fun i : J => shift τ g i.val
  obtain ⟨x,y,hx,hy,z⟩ := twoContacts t ne p Q H f g cap
    (fun i y => by unfold f shift; split; exact cl _ (col _); exact col _) col
    (fun i => i.property) (fun i y => by unfold f shift; split <;> simp)
    good ⟨s,hs⟩ u hu
  have same (a : V → Bool) (d : a x = a y) : ListCol G U (leftOver Q H (shift τ g a)) := by
    by_contra h
    cases w : a y with
    | false =>
      exact z ⟨a,h⟩ (by simp [f,shift,d,w]) (by simp [f,shift,w])
    | true =>
      let b := fun v => !(a v)
      have e : shift τ g b = τ ∘ shift τ g a := by
        ext v
        cases i : a v <;> simp [shift,b,i,p (g v)]
      have n : ¬ListCol G U (leftOver Q H (shift τ g b)) := e ▸ rename p cl h
      exact z ⟨b,n⟩ (by simp [f,shift,b,d,w]) (by simp [f,shift,b,w])
  exact ⟨x,y,hx,hy,fun h => hs (same s (congrArg s h)),same⟩

theorem pieceProtect (cap : Cap G) (m : U ∈ pieces G) (p : Involutive τ)
    (cl : ∀ c < 4, τ c < 4) {g : V → ℕ} (col : ∀ y, g y < 4)
    (good : ListCol G U (lists G g)) :
    (∀ s, ListCol G U (lists G (shift τ g s))) ∨
    ∃ x ∈ highs G, ∃ y ∈ highs G, x ≠ y ∧
      ∀ s : V → Bool, s x = s y → ListCol G U (lists G (shift τ g s)) := by
  have ne : U.Nonempty := by
    obtain ⟨r,_,rfl⟩ := mem_image.mp m
    exact ⟨r,inRegion.mpr .refl⟩
  have size : ∀ x ∈ U, degIn G U x + #(anchors G (highs G) x) ≤ #(range 4) := by
    intro x l
    obtain ⟨e,a⟩ := splitDegree m l
    have n : G.degree x ≠ 5 := fun h => (mem_sdiff.mp a).2 (mem_filter.mpr ⟨mem_univ x,h⟩)
    have := cap x
    rw [card_range]
    change degIn G U x + degIn G (highs G) x ≤ 4
    omega
  rcases protect (allBalanced m) ne p (Q := range 4)
    (fun c l => mem_range.mpr (cl c (mem_range.mp l))) size
    (fun y => mem_range.mpr (col y)) good with h|⟨x,y,⟨_,_,a⟩,⟨_,_,b⟩,d,k⟩
  · exact .inl h
  exact .inr ⟨x,(mem_anchors.mp a).1,y,(mem_anchors.mp b).1,d,k⟩

end Reopen.Door.Clear.Tri.Signed.Binary
open Reopen.Door.Clear.Tri.Signed.Binary
#print axioms pairwise
#print axioms protect
#print axioms pieceProtect
