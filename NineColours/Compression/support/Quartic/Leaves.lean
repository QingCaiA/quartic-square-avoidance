import Quartic.Six
namespace Quartic.Fan
variable {V : Type} {g K : V → V → Prop} {x i j k l p r a b u v z t y w : V} {q : ℕ}
  {c : V → V → Fin q} {P : V → V → V → V → Prop}

/-- No more than one residual square at i, up to traversal. -/
def Once (g : V → V → Prop) (x i : V) :=
  ∀ ⦃p z t a b d⦄, Box g x i p z t → Box g x i a b d →
    b = z ∧ ((a = p ∧ d = t) ∨ (a = t ∧ d = p))

def Live (g : V → V → Prop) (x i p : V) := ∃ z t, Box g x i p z t
def Risk (g : V → V → Prop) (x i j p : V) :=
  Wing g x i j p ∧ Live g x i p ∧ Live g x j p

theorem Double.risk (s : Route g x c P) (m : Double g x (mark P) i j p) : Risk g x i j p := by
  obtain ⟨w,⟨_,_,a'⟩,⟨_,_,b'⟩⟩ := m
  exact ⟨w,⟨_,_,s.box a'⟩,⟨_,_,s.box b'⟩⟩

theorem Once.light (h : Once g x i) (w : Route g x c P) : Light (mark P) i := by
  rintro p r ⟨z,t,a⟩ ⟨u,v,b⟩
  obtain ⟨rfl,⟨e,_⟩|⟨rfl,rfl⟩⟩ := h (w.box a) (w.box b)
  · exact e.symm
  exact (w.split a (w.rev (w.half b))).elim

def BoundAt (g : V → V → Prop) (x i : V) :=
  ∀ a b r, Risk g x a b r → a = i ∨ b = i

def Leaves (g : V → V → Prop) (x j : V) :=
  (∀ a p, Risk g x a j p → Once g x a) ∧
  (∀ a b p r t, Risk g x a j p → Risk g x b j r → ¬Wing g x a b t)

theorem fanPins (h : Hub g x) (z' : Guard g x K c)
    (center : ∀ a b r, Double g x K a b r → a = j ∨ b = j)
    (single : ∀ a p, Double g x K a j p → Light K a)
    (sep : ∀ a b p r t, Double g x K a j p → Double g x K b j r → ¬Wing g x a b t) :
    ∃ A d, Pins g x K c A d := by
  classical
  let A (a) := ∃ p, Double g x K a j p
  let d (a) := if y' : A a then c j y'.choose else c j j
  have value {a p} (u' : Double g x K a j p) : d a = c j p := by
    have y' : A a := ⟨p,u'⟩
    have v' : Double g x K a j y'.choose := y'.choose_spec
    unfold d
    rw [dif_pos y',single a p u' v'.2.1 u'.2.1]
  refine ⟨A,d,?_,?_,?_,?_⟩
  · rintro a b ga gb ⟨p,n⟩ ⟨r,o⟩ y'
    rw [value n,value o] at y'
    have := z'.proper.inj n.2.2 o.2.2 y'
    subst r
    exact h.other n.1.out n.1.right n.1.second ga n.1.first gb o.1.first n.1.ne.symm o.1.ne.symm
  · rintro a _ ⟨p,n⟩
    exact ⟨j,p,n.1.right,n.2.2,value n⟩
  · rintro a b ⟨p,n⟩ k' eq
    have := single a p n k' n.2.1
    subst b
    exact n.1.ne (z'.proper.inj (z'.sym k') (z'.sym n.2.2)
      ((z'.proper.sym (z'.sym k')).trans (eq.symm.trans ((value n).trans (z'.proper.sym n.2.2)))))
  intro a b p n
  by_cases ma : A a
  · obtain ⟨r,o⟩ := ma
    have nb : ¬ A b := by rintro ⟨t',v'⟩;exact sep a b r t' p o v' n
    by_cases ak : K a p
    · obtain ⟨rfl,rfl⟩ := o.unique h (single a r o) n ak
      exact .inr (.inr (.inl ⟨⟨_,o⟩,o.2.2,value o⟩))
    exact .inr (.inl ⟨nb,ak⟩)
  by_cases mb : A b
  · obtain ⟨r,o⟩ := mb
    by_cases bk : K b p
    · obtain ⟨rfl,rfl⟩ := o.unique h (single b r o) n.rev bk
      exact .inr (.inr (.inr ⟨⟨_,o⟩,o.2.2,value o⟩))
    exact .inl ⟨ma,bk⟩
  by_cases bk : K b p
  · refine .inr (.inl ⟨mb,fun ak => ?_⟩)
    have o : Double g x K a b p := ⟨n,ak,bk⟩
    rcases center a b p o with rfl|rfl
    · exact mb ⟨p,o.rev⟩
    exact ma ⟨p,o⟩
  exact .inl ⟨ma,bk⟩

theorem prune [Fintype V] (h : Hub g x) (deg : AtMost g 4) (hq : 25 ≤ q)
    (atJ : BoundAt g x j) (cond : Once g x j ∨ Leaves g x j) :
    Free g q ↔ Free (dropAt g x) q := by
  refine ⟨fun a => restrict a x,?_⟩
  rintro ⟨c,z',l'⟩
  obtain ⟨P,s⟩ := select h.simple z' l'
  have center : ∀ a b r, Double g x (mark P) a b r → a = j ∨ b = j :=
    fun a b r o => atJ a b r (o.risk s)
  rcases cond with o|⟨small,sep⟩
  · by_cases n : ∃ a b p, Double g x (mark P) a b p
    · obtain ⟨a,b,p,m⟩ := n
      rcases center a b p m with rfl|rfl
      · exact one h deg hq s.kept.guard m (o.light s) center
      exact one h deg hq s.kept.guard m.rev (o.light s) center
    push_neg at n
    exact zero h deg hq s.kept.guard n
  obtain ⟨_,_,y'⟩ := fanPins h s.kept.guard center (fun a p n => (small a p (n.risk s)).light s)
    (fun a b p r t n m => sep a b p r t (n.risk s) (m.risk s))
  obtain ⟨_,y,o,_⟩ := pins h deg hq s.kept.guard y'
  exact ⟨_,y,o⟩

end Quartic.Fan
