import Quartic.Fan
namespace Quartic.Fan
variable {V : Type} {g : V → V → Prop} {K : V → V → Prop} {A : V → Prop}
  {x i j p r a b u v : V} {q : ℕ} {c : V → V → Fin q} {d f : V → Fin q}

def Leg (g : V → V → Prop) (x : V) (K : V → V → Prop) (A : V → Prop) (i j p : V) :=
  Wing g x i j p ∧ ¬A i ∧ ¬K j p

def Hit (g : V → V → Prop) (x : V) (K : V → V → Prop) (A : V → Prop) (i a b : V) :=
  Leg g x K A i a b ∨ Leg g x K A i b a

theorem Hub.sep (h : Hub g x) (w : Wing g x i j p) : ¬g x p :=
  fun e => h.tri w.left e w.first

theorem Hit.rev (t : Hit g x K A i a b) : Hit g x K A i b a := Or.symm t

theorem Hit.root (t : Hit g x K A i a b) : g x i ∧ ¬A i := by
  rcases t with w|w <;> exact ⟨w.1.left,w.2.1⟩

theorem Hit.one (h : Hub g x) (t : Hit g x K A i a b) (w : Hit g x K A j a b) : i = j := by
  rcases t with ⟨s,_⟩|⟨s,_⟩ <;> rcases w with ⟨z,_⟩|⟨z,_⟩
  · exact h.other s.out s.right s.second s.left s.first z.left z.first s.ne.symm z.ne.symm
  · exact (h.sep s z.right).elim
  · exact (h.sep s z.right).elim
  exact h.other s.out s.right s.second s.left s.first z.left z.first s.ne.symm z.ne.symm

theorem Hit.matching (h : Hub g x) (t : Hit g x K A i a b) (w : Hit g x K A i a u) :
    b = u := by
  rcases t with ⟨s,_⟩|⟨s,_⟩ <;> rcases w with ⟨z,_⟩|⟨z,_⟩
  · exact h.corner s.left s.right s.ne s.first s.second s.out z.first z.second z.out
  · exact (h.sep z s.right).elim
  · exact (h.sep s z.right).elim
  exact h.other s.out s.left s.first s.right s.second z.right z.second s.ne z.ne

theorem Hit.miss (h : Hub g x) (t : Hit g x K A i a b) : a ≠ i := by
  rcases t with ⟨s,_⟩|⟨s,_⟩
  · exact s.ne.symm
  exact fun z => h.sep s (z.symm ▸ s.left)

theorem Hit.block (l : Palette g x c f) (t : Hit g x K A i a b) (e : dropAt g x a u) :
    f i ≠ c a u := by
  rcases t with ⟨s,_⟩|⟨s,_⟩
  · exact l.near s.left s.right e
  exact l.far s.left s.first s.out e

theorem Hit.no (z : Kept g x c K) (k : K a b) (t : Hit g x K A i a b) : False := by
  rcases t with s|s
  · exact s.2.2 k
  exact s.2.2 (z.sym k)

noncomputable def spoke (A : V → Prop) (d f : V → Fin q) (i : V) : Fin q := by
  classical
  exact if A i then d i else f i

noncomputable def ink (g : V → V → Prop) (x : V) (K : V → V → Prop) (A : V → Prop)
    (c : V → V → Fin q) (d f : V → Fin q) (a b : V) : Fin q := by
  classical
  exact if a = x then spoke A d f b else if b = x then spoke A d f a
    else if m : ∃ i, Hit g x K A i a b then f m.choose else c a b

theorem InkSide (e : dropAt g x a b) (t : Hit g x K A i a b) (h : Hub g x) :
    ink g x K A c d f a b = f i := by
  have m : ∃ j, Hit g x K A j a b := ⟨_,t⟩
  simp only [ink,if_neg e.2.1,if_neg e.2.2,dif_pos m,Hit.one h m.choose_spec t]

theorem unchanged (e : dropAt g x a b) (m : ¬∃ i, Hit g x K A i a b) :
    ink g x K A c d f a b = c a b := by
  simp only [ink,if_neg e.2.1,if_neg e.2.2,dif_neg m]

theorem same (z : Kept g x c K) (k : K a b) : ink g x K A c d f a b = c a b :=
  unchanged (z.sub k) (by rintro ⟨_,t⟩; exact Hit.no z k t)

theorem classify (e : dropAt g x a b) (h : Hub g x) :
    ink g x K A c d f a b = c a b ∨ ∃ i, Hit g x K A i a b ∧ ink g x K A c d f a b = f i := by
  by_cases m : ∃ i, Hit g x K A i a b
  · obtain ⟨i,t⟩ := m
    exact .inr ⟨_,t,InkSide e t h⟩
  exact .inl (unchanged e m)

theorem back (s : Simple g) (e : dropAt g x a b) : dropAt g x b a :=
  ⟨s.2 _ _ e.1,e.2.2,e.2.1⟩

theorem inner (h : Hub g x) (z : Kept g x c K) (l : Palette g x c f) :
    Proper (dropAt g x) (ink g x K A c d f) := by
  constructor
  · intro a b e
    by_cases m : ∃ i, Hit g x K A i a b
    · obtain ⟨i,t⟩ := m
      rw [InkSide e t h,InkSide (back h.simple e) t.rev h]
    have n : ¬∃ i, Hit g x K A i b a := by rintro ⟨i,t⟩; exact m ⟨i,t.rev⟩
    rw [unchanged e m,unchanged (back h.simple e) n,z.proper.sym e]
  intro a b u e t eq
  rcases classify (c:=c) (f:=f) (A:=A) (d:=d) (K:=K) e h with y|⟨i,m,y⟩ <;>
    rcases classify (c:=c) (f:=f) (A:=A) (d:=d) (K:=K) t h with w|⟨j,n,w⟩ <;>
    rw [y,w] at eq
  · exact z.proper.inj e t eq
  · exact (n.block l e eq.symm).elim
  · exact (m.block l t eq).elim
  have := l.inj m.root.1 n.root.1 eq
  subst j
  exact Hit.matching h m n

theorem oldFresh (rdy : Ready g x c K A d) (l : Palette g x c f)
    (s : g x i) (t : g x j) (a' : A i) : d i ≠ f j := by
  obtain ⟨k,p,h,e,z⟩ := rdy.source s a'
  exact fun y => l.near t h e (y.symm.trans z)

theorem inject (rdy : Ready g x c K A d) (l : Palette g x c f)
    (s : g x i) (t : g x j) (a' : spoke A d f i = spoke A d f j) : i = j := by
  unfold spoke at a'
  split at a' <;> split at a'
  · exact rdy.diff s t ‹A i› ‹A j› a'
  · exact (oldFresh rdy l s t ‹A i› a').elim
  · exact (oldFresh rdy l t s ‹A j› a'.symm).elim
  exact l.inj s t a'

theorem avoid (h : Hub g x) (rdy : Ready g x c K A d) (l : Palette g x c f)
    (s : g x i) (e : dropAt g x i b) : spoke A d f i ≠ ink g x K A c d f i b := by
  intro eq
  rcases classify (c:=c) (f:=f) (A:=A) (d:=d) (K:=K) e h with y|⟨j,t,y⟩ <;>
    rw [y] at eq <;> unfold spoke at eq <;> split at eq
  · exact rdy.avoid s ‹A i› e eq
  · exact l.near s s e eq
  · exact oldFresh rdy l s t.root.1 ‹A i› eq
  exact t.miss h (l.inj s t.root.1 eq)

theorem clean (h : Hub g x) (z : Kept g x c K) (rdy : Ready g x c K A d) (l : Palette g x c f) :
    Proper g (ink g x K A c d f) := by
  have inner' := inner (A:=A) (d:=d) h z l
  constructor
  · intro a b e
    by_cases ha : a = x
    · subst a; simp [ink,away h.simple e]
    by_cases hb : b = x
    · subst b; simp [ink,ha]
    exact inner'.sym ⟨e,ha,hb⟩
  intro a b u e t eq
  by_cases ha : a = x
  · subst a
    apply inject rdy l e t
    simpa only [ink,if_true] using eq
  by_cases hb : b = x
  · subst b
    by_cases hu : u = x
    · exact hu.symm
    exact (avoid h rdy l (h.simple.2 _ _ e) ⟨t,ha,hu⟩
      ((show ink g x K A c d f a x = spoke A d f a by simp [ink,ha]).symm.trans eq)).elim
  by_cases hu : u = x
  · subst u
    exact (avoid h rdy l (h.simple.2 _ _ t) ⟨e,ha,hb⟩
      ((show ink g x K A c d f a x = spoke A d f a by simp [ink,ha]).symm.trans eq.symm)).elim
  exact inner'.inj ⟨e,ha,hb⟩ ⟨t,ha,hu⟩ eq

end Quartic.Fan
