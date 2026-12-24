import TripleCuts

/-! Gluing two systems and carrying paths across the join. -/
namespace TripleCuts
open Relation
variable {X Y Z : Type}

theorem Path.back {P : Paint X → Prop} {f g} (h : Path P f g) : Path P g f := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨a,b,z,fz⟩ := e
    exact .head ⟨b,a,z,fun x => (fz x).symm⟩ ih

structure Board (X : Type) where
  ok : Paint X → Prop
  rename : ∀ {f}, ok f → ∀ p : Perm, ok (p ∘ f)
  spare : X → Prop
  apart : X → X → Prop

structure Flexible (A : Board X) : Prop where
  exists_ok : ∃ f, A.ok f
  connected : ∀ {f g}, A.ok f → A.ok g → Path A.ok f g
  separate : ∀ {x y}, x ≠ y → ∃ f, A.ok f ∧ f x ≠ f y
  matchPair : ∀ {x y}, A.apart x y → A.spare x → A.spare y → ∃ f, A.ok f ∧ f x = f y

/-- A crossing row shows either a single port or a pair on this side.
Blank pads a cut of fewer than two rows. -/
inductive End (X : Type)
  | blank
  | pin (x : X)
  | pair (x y : X)

def missing (a b : C) : Option C :=
  if a = b then none else some ⟨(3 - a.val - b.val) % 3, Nat.mod_lt _ (by decide)⟩

theorem missing_iff (a b c : C) :
    missing a b = some c ↔ a ≠ b ∧ a ≠ c ∧ b ≠ c := by revert a b c; decide

def val (f : Paint X) : End X → Option C
  | .blank => none
  | .pin x => some (f x)
  | .pair x y => missing (f x) (f y)

theorem val_map (f : Paint X) (p : Perm) (e : End X) :
    val (p ∘ f) e = (val f e).map p := by
  cases e with
  | blank | pin => rfl
  | pair x y =>
    simp only [val,Function.comp_apply]
    by_cases h : f x = f y
    · simp [missing,h]
    have ne : missing (f x) (f y) ≠ none := by simp [missing,h]
    cases eq : missing (f x) (f y) with
    | none => contradiction
    | some c =>
      rw [Option.map_some,missing_iff]
      simpa only [ne_eq,Equiv.apply_eq_iff_eq] using (missing_iff _ _ _).mp eq

theorem val_stable {f g : Paint X} {z : C} (h : Fix z f g) (e : End X) :
    Stable z (val f e) (val g e) := by
  intro i j a b
  cases e with
  | blank => contradiction
  | pin x =>
    simp only [val,Option.some.injEq] at a b
    rw [← a,← b]
    exact h x
  | pair x y =>
    have ai := (missing_iff _ _ _).mp a
    have bj := (missing_iff _ _ _).mp b
    have nz : ∀ a b c w : C, a ≠ b ∧ a ≠ c ∧ b ≠ c → (c = w ↔ a ≠ w ∧ b ≠ w) := by decide
    rw [nz _ _ _ z ai,nz _ _ _ z bj,ne_eq,ne_eq,h x,h y]

structure Wires (X Y : Type) where
  a : End X
  b : End Y
  d : End X
  e : End Y

variable (A : Board X) (B : Board Y) (W : Wires X Y)

def legal (f : Paint X) (g : Paint Y) :=
  A.ok f ∧ B.ok g ∧ Clear (val f W.a) (val g W.b) ∧ Clear (val f W.d) (val g W.e)

def Wires.rev (w : Wires X Y) : Wires Y X := ⟨w.b,w.a,w.e,w.d⟩

theorem reverse {f g} (h : legal A B W f g) : legal B A W.rev g f :=
  ⟨h.2.1,h.1,h.2.2.1.symm,h.2.2.2.symm⟩

theorem rename {f g} (h : legal A B W f g) (p : Perm) :
    legal A B W (p ∘ f) (p ∘ g) := by
  unfold legal
  simp only [val_map]
  exact ⟨A.rename h.1 p,B.rename h.2.1 p,h.2.2.1.map p,h.2.2.2.map p⟩

theorem fit {f g} (hf : A.ok f) (hg : B.ok g) :
    ∃ p : Perm, legal A B W f (p ∘ g) := by
  obtain ⟨i,h,k⟩ := avoid (val f W.a) (val g W.b) (val f W.d) (val g W.e)
  exact ⟨reflAt i,hf,B.rename hg _,by rw [val_map]; exact h,by rw [val_map]; exact k⟩

variable {P : Paint Z → Prop} {M : Paint X → Paint Y → Paint Z}
    (edge : ∀ {f f' g g' z}, legal A B W f g → legal A B W f' g' →
      Fix z f f' → Fix z g g' → Path P (M f g) (M f' g'))

include edge in
theorem align {f g} (old : legal A B W f g) (p : Perm)
    (ok : legal A B W f (p ∘ g)) : Path P (M f g) (M f (p ∘ g)) := by
  by_cases h : ∃ i, p i = i
  · obtain ⟨i,hi⟩ := h
    apply edge (z := i) old ok (fun _ => Iff.rfl)
    intro j
    exact ⟨fun e => (congrArg p e).trans hi,fun e => p.injective (e.trans hi.symm)⟩
  obtain ⟨z,u,v⟩ := avoid (val f W.a) (val g W.b) (val f W.d) (val g W.e)
  have mid : legal A B W f (reflAt z ∘ g) :=
    ⟨old.1,B.rename old.2.1 _,by rw [val_map]; exact u,by rw [val_map]; exact v⟩
  have first := edge (z := z) old mid (fun _ => Iff.rfl) (fun j =>
    ⟨fun e => (congrArg (reflAt z) e).trans (reflection z),
     fun e => (reflAt z).injective (e.trans (reflection z).symm)⟩)
  obtain ⟨i,hi⟩ := meets p h z
  apply first.trans
  apply edge (z := p i) mid ok (fun _ => Iff.rfl)
  intro j
  exact ⟨fun e => congrArg p ((reflAt z).injective (e.trans hi.symm)),
    fun e => (congrArg (reflAt z) (p.injective e)).trans hi⟩

include edge in
/-- Follow an arbitrary path on the left while changing only the names
of the colors on the right. -/
theorem carry {f f' g} (old : legal A B W f g) (path : Path A.ok f f') :
    ∃ p : Perm, legal A B W f' (p ∘ g) ∧ Path P (M f g) (M f' (p ∘ g)) := by
  induction path with
  | refl => exact ⟨Equiv.refl C,old,.refl⟩
  | @tail s t _ e ih =>
    obtain ⟨p,cur,h⟩ := ih
    obtain ⟨_,ok,z,fix⟩ := e
    obtain ⟨q,r,zqr,qa,qd,ra,rd⟩ := sync z (val (p ∘ g) W.b) (val (p ∘ g) W.e)
      (val_stable fix W.a) (val_stable fix W.d)
    have a : legal A B W s (q ∘ (p ∘ g)) :=
      ⟨cur.1,B.rename cur.2.1 q,by rw [val_map]; exact qa,by rw [val_map]; exact qd⟩
    have b : legal A B W t (r ∘ (p ∘ g)) :=
      ⟨ok,B.rename cur.2.1 r,by rw [val_map]; exact ra,by rw [val_map]; exact rd⟩
    exact ⟨p.trans r,b,h.trans ((align A B W edge cur q a).trans
      (edge a b fix (fun j => zqr (p (g j)))))⟩

def join (h : Paint (X ⊕ Y)) : Prop := legal A B W (h ∘ Sum.inl) (h ∘ Sum.inr)

/-- A whole side can change all color names in at most two moves. -/
theorem relabel_path {f} (h : A.ok f) (p : Perm) : Path A.ok f (p ∘ f) := by
  by_cases e : ∃ i, p i = i
  · obtain ⟨i,hi⟩ := e
    exact .single ⟨h,A.rename h p,i,fun _ =>
      ⟨fun t => (congrArg p t).trans hi, fun t => p.injective (t.trans hi.symm)⟩⟩
  obtain ⟨i,hi⟩ := meets p e 0
  have mid := A.rename h (reflAt 0)
  exact .head ⟨h,mid,0,fun _ =>
      ⟨fun t => (congrArg (reflAt 0) t).trans (reflection 0),
       fun t => (reflAt 0).injective (t.trans (reflection 0).symm)⟩⟩
    (.single ⟨mid,A.rename h p,p i,fun _ =>
      ⟨fun t => congrArg p ((reflAt 0).injective (t.trans hi.symm)),
       fun t => (congrArg (reflAt 0) (p.injective t)).trans hi⟩⟩)

/-- The components of a join are determined by those of its two sides.
No connectivity assumption on either side is needed. -/
theorem join_paths {f g} (hf : join A B W f) (hg : join A B W g)
    (l : Path A.ok (f ∘ Sum.inl) (g ∘ Sum.inl))
    (r : Path B.ok (f ∘ Sum.inr) (g ∘ Sum.inr)) : Path (join A B W) f g := by
  let m (s : Paint X) (t : Paint Y) : Paint (X ⊕ Y) := Sum.elim s t
  have step {s s' t t' z} (u : legal A B W s t) (v : legal A B W s' t')
      (x : Fix z s s') (y : Fix z t t') :
      Path (join A B W) (m s t) (m s' t') :=
    .single ⟨u,v,z,fun i => by cases i with
      | inl a => exact x a
      | inr a => exact y a⟩
  have back {t t' s s' z} (u : legal B A W.rev t s) (v : legal B A W.rev t' s')
      (y : Fix z t t') (x : Fix z s s') :
      Path (join A B W) (m s t) (m s' t') :=
    step (reverse _ _ _ u) (reverse _ _ _ v) x y
  have eta (k : Paint (X ⊕ Y)) : m (k ∘ Sum.inl) (k ∘ Sum.inr) = k := by
    funext i
    cases i <;> rfl
  unfold join at hf hg
  obtain ⟨p,hp,first⟩ := carry A B W (M := m) step hf l
  obtain ⟨q,hq,second⟩ := carry B A W.rev (M := fun t s => m s t) back
    (reverse A B W hp) ((Path.back (relabel_path B hf.2.1 p)).trans r)
  have last := align B A W.rev (M := fun t s => m s t) back (reverse A B W hg) q hq
  rw [eta] at first last
  exact first.trans (second.trans (Path.back last))

theorem connect (ha : Flexible A) (hb : Flexible B) {f g} (hf : join A B W f)
    (hg : join A B W g) : Path (join A B W) f g :=
  join_paths A B W hf hg (ha.connected hf.1 hg.1) (hb.connected hf.2.1 hg.2.1)

/-- Even an arbitrary other side cannot obstruct matching a pair within
one side, provided only two good rows cross the cut. -/
theorem project_left {f g} (hf : join A B W f) (hg : A.ok g)
    (l : Path A.ok (f ∘ Sum.inl) g) :
    ∃ t, join A B W t ∧ Path (join A B W) f t ∧ t ∘ Sum.inl = g := by
  obtain ⟨p,ok⟩ := fit A B W hg hf.2.1
  exact ⟨Sum.elim g (p ∘ f ∘ Sum.inr),ok,join_paths A B W hf ok l
    (relabel_path B hf.2.1 p),rfl⟩

/-- A permanent defect across two retained rows forces a full row or
column on the permutation board, for *every* pair of reachable states. -/
theorem closed_cut {f} (hf : join A B W f) (l : End X) (r : End Y)
    (trap : ∀ t, join A B W t → Path (join A B W) f t →
      ¬ Clear (val (t ∘ Sum.inl) l) (val (t ∘ Sum.inr) r))
    {g h} (hg : A.ok g) (hh : B.ok h)
    (left : Path A.ok (f ∘ Sum.inl) g) (right : Path B.ok (f ∘ Sum.inr) h) :
    ∃ a b d e i j,
      val g W.a = some a ∧ val h W.b = some b ∧
      val g W.d = some d ∧ val h W.e = some e ∧
      val g l = some i ∧ val h r = some j ∧ line a d i b e j := by
  have block (p : Perm) (u : Clear (val g W.a) ((val h W.b).map p))
      (v : Clear (val g W.d) ((val h W.e).map p)) :
      ¬ Clear (val g l) ((val h r).map p) := by
    have ok : join A B W (Sum.elim g (p ∘ h)) :=
      ⟨hg,B.rename hh p,by change Clear (val g W.a) (val (p ∘ h) W.b); rwa [val_map],
        by change Clear (val g W.d) (val (p ∘ h) W.e); rwa [val_map]⟩
    have t := trap _ ok (join_paths A B W hf ok left (right.trans (relabel_path B hh p)))
    change ¬ Clear (val g l) (val (p ∘ h) r) at t
    rwa [val_map] at t
  have active {x y : Option C} {p : Perm} (no : ¬ Clear x (y.map p)) :
      ∃ i j, x = some i ∧ y = some j := by
    unfold Clear at no
    push Not at no
    obtain ⟨i,hi,k⟩ := no
    obtain ⟨j,hj,_⟩ := Option.map_eq_some_iff.mp k
    exact ⟨i,j,hi,hj⟩
  obtain ⟨p,u,v⟩ := avoid (val g W.a) (val h W.b) (val g W.d) (val h W.e)
  obtain ⟨i,j,hi,hj⟩ := active (block _ u v)
  obtain ⟨q,t,s⟩ := avoid (val g W.d) (val h W.e) (val g l) (val h r)
  obtain ⟨a,b,ha,hb⟩ := active (p := reflAt q) (x := val g W.a) (y := val h W.b)
    (fun e => block _ e t s)
  obtain ⟨m,x,y⟩ := avoid (val g W.a) (val h W.b) (val g l) (val h r)
  obtain ⟨d,e,hd,he⟩ := active (p := reflAt m) (x := val g W.d) (y := val h W.e)
    (fun e => block _ x e y)
  refine ⟨a,b,d,e,i,j,ha,hb,hd,he,hi,hj,three_squares ?_⟩
  intro n
  have no := block n
  simp only [ha,hb,hd,he,hi,hj,Option.map_some,Clear,Option.some.injEq] at no
  grind

def CanDrop (a : End X) := ∃ f, A.ok f ∧ val f a = none

def Usable : End X → Prop
  | .pair x y => A.apart x y ∧ A.spare x ∧ A.spare y
  | _ => True

def Valid (a : End X) (b : End Y) :=
  Usable A a ∧ Usable B b ∧ ((∀ x, a ≠ .pin x) ∨ (∀ y, b ≠ .pin y))

theorem drop (h : Flexible A) {a : End X} (u : Usable A a) (ne : ∀ x, a ≠ .pin x) :
    CanDrop A a := by
  cases a with
  | blank =>
    obtain ⟨f,hf⟩ := h.exists_ok
    exact ⟨f,hf,rfl⟩
  | pin x => exact (ne x rfl).elim
  | pair x y =>
    obtain ⟨f,hf,e⟩ := h.matchPair u.1 u.2.1 u.2.2
    exact ⟨f,hf,by simp [val,missing,e]⟩

theorem off (h : Flexible A) {a : End X} (u : Usable A a) {x : X} (ne : a ≠ .pin x) :
    ∃ f, A.ok f ∧ val f a ≠ some (f x) := by
  by_cases pin : ∃ y, a = .pin y
  · obtain ⟨y,rfl⟩ := pin
    obtain ⟨f,hf,e⟩ := h.separate (show y ≠ x by rintro rfl; contradiction)
    exact ⟨f,hf,by simpa [val]⟩
  push Not at pin
  obtain ⟨f,hf,e⟩ := drop A h u pin
  exact ⟨f,hf,by simp [e]⟩

theorem either_drop (ha : Flexible A) (hb : Flexible B)
    {a : End X} {b : End Y} (h : Valid A B a b) :
    CanDrop A a ∨ CanDrop B b :=
  h.2.2.imp (drop A ha h.1) (drop B hb h.2.1)

theorem crossing_diff (ha : Flexible A) (hb : Flexible B)
    (h : Valid A B W.a W.b) (x : X) (y : Y) :
    ∃ f g, legal A B W f g ∧ f x ≠ g y := by
  have init : ∃ f g, A.ok f ∧ B.ok g ∧ (val f W.a = none ∨ val g W.b = none) := by
    obtain ⟨s,hs⟩ := ha.exists_ok
    obtain ⟨t,ht⟩ := hb.exists_ok
    rcases either_drop A B ha hb h with ⟨f,hf,k⟩|⟨g,hg,k⟩
    · exact ⟨f,t,hf,ht,.inl k⟩
    exact ⟨s,g,hs,hg,.inr k⟩
  obtain ⟨f,g,hf,hg,blank⟩ := init
  obtain ⟨i,u,v⟩ := avoid (some (f x)) (some (g y)) (val f W.d) (val g W.e)
  refine ⟨f,reflAt i ∘ g,⟨hf,B.rename hg _,?_,by rw [val_map]; exact v⟩,
    fun e => u _ rfl (congrArg some e.symm)⟩
  rw [val_map]
  rcases blank with h|h <;> simp [Clear,h]

theorem crossing_same (ha : Flexible A) (hb : Flexible B)
    (h : Valid A B W.a W.b) (k : Valid A B W.d W.e)
    {x : X} {y : Y} (sx : W.a = .pin x → W.d ≠ .pin x)
    (sy : W.b = .pin y → W.e ≠ .pin y) :
    ∃ f g, legal A B W f g ∧ f x = g y := by
  have first {f g} (hf : A.ok f) (hg : B.ok g)
      (gone : val f W.a = none ∨ val g W.b = none)
      (ne : val f W.d = some (f x) → val g W.e ≠ some (g y)) :
      ∃ f g, legal A B W f g ∧ f x = g y := by
    obtain ⟨p,e,ok⟩ := prescribe ne
    refine ⟨f,p ∘ g,⟨hf,B.rename hg _,?_,by rw [val_map]; exact ok⟩,e.symm⟩
    rw [val_map]
    rcases gone with u|u <;> simp [Clear,u]
  have second {f g} (hf : A.ok f) (hg : B.ok g)
      (gone : val f W.d = none ∨ val g W.e = none)
      (ne : val f W.a = some (f x) → val g W.b ≠ some (g y)) :
      ∃ f g, legal A B W f g ∧ f x = g y := by
    obtain ⟨p,e,ok⟩ := prescribe ne
    refine ⟨f,p ∘ g,⟨hf,B.rename hg _,by rw [val_map]; exact ok,?_⟩,e.symm⟩
    rw [val_map]
    rcases gone with u|u <;> simp [Clear,u]
  rcases either_drop A B ha hb h with ⟨f,hf,u⟩|⟨g,hg,u⟩
  · by_cases ey : W.e = .pin y
    · obtain ⟨s,hs,v⟩ := drop A ha k.1 (k.2.2.resolve_right (fun he => he y ey))
      obtain ⟨t,ht,nt⟩ := off B hb h.2.1 (fun by' => sy by' ey)
      exact second hs ht (.inl v) (fun _ => nt)
    obtain ⟨g,hg,ng⟩ := off B hb k.2.1 ey
    exact first hf hg (.inl u) (fun _ => ng)
  by_cases dx : W.d = .pin x
  · obtain ⟨t,ht,v⟩ := drop B hb k.2.1 (k.2.2.resolve_left (fun hd => hd x dx))
    obtain ⟨s,hs,ns⟩ := off A ha h.1 (fun ax => sx ax dx)
    exact second hs ht (.inr v) (fun eq => (ns eq).elim)
  obtain ⟨f,hf,nf⟩ := off A ha k.1 dx
  exact first hf hg (.inr u) (fun eq => (nf eq).elim)

/-- Spare is a sufficient bookkeeping label for the next join. It is
allowed to overestimate physical capacity. A port actually used at most
once is never lost under these rules. -/
def combine : Board (X ⊕ Y) where
  ok := join A B W
  rename := fun h p => rename A B W h p
  spare := Sum.elim (fun x => A.spare x ∧ (W.a = .pin x → W.d ≠ .pin x))
    (fun y => B.spare y ∧ (W.b = .pin y → W.e ≠ .pin y))
  apart
    | .inl x, .inl y => A.apart x y
    | .inr x, .inr y => B.apart x y
    | _, _ => True

theorem glue (ha : Flexible A) (hb : Flexible B)
    (h : Valid A B W.a W.b) (k : Valid A B W.d W.e) :
    Flexible (combine A B W) := by
  have left {f} (hf : A.ok f) : ∃ g, legal A B W f g := by
    obtain ⟨t,ht⟩ := hb.exists_ok
    obtain ⟨_,ok⟩ := fit A B W hf ht
    exact ⟨_,ok⟩
  have right {g} (hg : B.ok g) : ∃ f, legal A B W f g := by
    obtain ⟨s,hs⟩ := ha.exists_ok
    obtain ⟨_,ok⟩ := fit B A W.rev hg hs
    exact ⟨_,reverse B A W.rev ok⟩
  refine ⟨?_,connect A B W ha hb,?_,?_⟩
  · obtain ⟨f,hf⟩ := ha.exists_ok
    obtain ⟨g,hg⟩ := left hf
    exact ⟨Sum.elim f g,hg⟩
  · rintro (x|x) (y|y) ne
    · obtain ⟨f,hf,u⟩ := ha.separate (fun e => ne (congrArg Sum.inl e))
      obtain ⟨g,hg⟩ := left hf
      exact ⟨Sum.elim f g,hg,u⟩
    · obtain ⟨f,g,ok,u⟩ := crossing_diff A B W ha hb h x y
      exact ⟨Sum.elim f g,ok,u⟩
    · obtain ⟨f,g,ok,u⟩ := crossing_diff A B W ha hb h y x
      exact ⟨Sum.elim f g,ok,u.symm⟩
    obtain ⟨g,hg,u⟩ := hb.separate (fun e => ne (congrArg Sum.inr e))
    obtain ⟨f,hf⟩ := right hg
    exact ⟨Sum.elim f g,hf,u⟩
  rintro (x|x) (y|y) apart sx sy
  · obtain ⟨f,hf,u⟩ := ha.matchPair apart sx.1 sy.1
    obtain ⟨g,hg⟩ := left hf
    exact ⟨Sum.elim f g,hg,u⟩
  · obtain ⟨f,g,ok,u⟩ := crossing_same A B W ha hb h k sx.2 sy.2
    exact ⟨Sum.elim f g,ok,u⟩
  · obtain ⟨f,g,ok,u⟩ := crossing_same A B W ha hb h k sy.2 sx.2
    exact ⟨Sum.elim f g,ok,u.symm⟩
  obtain ⟨g,hg,u⟩ := hb.matchPair apart sx.1 sy.1
  obtain ⟨f,hf⟩ := right hg
  exact ⟨Sum.elim f g,hf,u⟩

def triangle : Board C where
  ok := Function.Injective
  rename := fun h p => p.injective.comp h
  apart := fun _ _ => False
  spare := fun _ => True

theorem base : Flexible triangle := by
  refine ⟨⟨id,Function.injective_id⟩,?_,fun h => ⟨id,Function.injective_id,h⟩,
    fun h => False.elim h⟩
  intro f g hf hg
  let p := Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩
  let q := Equiv.ofBijective g ⟨hg,Finite.surjective_of_injective hg⟩
  by_cases eq : ∃ i, f i = g i
  · obtain ⟨i,hi⟩ := eq
    exact .single ⟨hf,hg,f i,fun j => by
      rw [(show Function.Injective f from hf).eq_iff,hi,(show Function.Injective g from hg).eq_iff]⟩
  obtain ⟨i,hi⟩ := meets (p.symm.trans q)
    (fun ⟨i,hi⟩ => eq ⟨p.symm i,(p.apply_symm_apply i).trans hi.symm⟩) 0
  let t := p.trans (reflAt 0)
  have first : Near f t := ⟨0,fun j =>
    ⟨fun e => (congrArg (reflAt 0) e).trans (reflection 0),
     fun e => (reflAt 0).injective (e.trans (reflection 0).symm)⟩⟩
  have second : Near t g := by
    refine ⟨reflAt 0 i,fun j => ?_⟩
    change reflAt 0 (p j) = reflAt 0 i ↔ q j = reflAt 0 i
    have he : reflAt 0 i = q (p.symm i) := hi
    rw [(reflAt 0).injective.eq_iff,he,q.injective.eq_iff,Equiv.eq_symm_apply]
  exact .head ⟨hf,t.injective,first⟩ (.single ⟨t.injective,hg,second⟩)

/-- Recursive cut certificate for the system of good rows, omitting r. -/
inductive Split : {T : Type} → Board T → Prop
  | leaf : Split triangle
  | node {U V : Type} {L : Board U} {R : Board V} (w : Wires U V) :
      Split L → Split R → Valid L R w.a w.b → Valid L R w.d w.e → Split (combine L R w)

theorem Split.flex {T} {D : Board T} (tree : Split D) : Flexible D := by
  induction tree with
  | leaf => exact base
  | node w _ _ h k ha hb => exact glue _ _ w ha hb h k

theorem escape (tree : Split A) {f} (hf : A.ok f) {x y : X}
    (apart : A.apart x y) (sx : A.spare x) (sy : A.spare y) :
    ∃ g, A.ok g ∧ Path A.ok f g ∧ g x = g y := by
  obtain ⟨g,hg,e⟩ := tree.flex.matchPair apart sx sy
  exact ⟨g,hg,tree.flex.connected hf hg,e⟩

#print axioms closed_cut
#print axioms join_paths
#print axioms project_left
#print axioms connect
#print axioms glue
#print axioms escape
end TripleCuts
