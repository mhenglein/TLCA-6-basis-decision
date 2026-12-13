import FrontierResearch.PackedForce

/-! Positive construction for a six-operand head with one unspecified
computation slot. Only the other slots are needed to build the open S. -/
namespace FrontierResearch.PackedActual
open T Parallel Consume Cancel
open PackedSwitch (slots u args fire check input)
open PackedCode (tower iter switch decode Code onK onCode)
open TriadRows (Row Env)
open PackedProbe (j checker)

def Shape (r : Row) := ∀ {n} (a b h : T n), ∃ c : T n,
  sub (slots a b h) r.term =
    h ⬝ iter (a ⬝ a ⬝ a) a 12 ⬝ iter (h ⬝ h) a 3 ⬝ iter (h ⬝ h ⬝ h) b 2 ⬝
      (h ⬝ h ⬝ h ⬝ h ⬝ b) ⬝ c ⬝ h

def pair (r d : Row) (a b : T n) :=
  u r d n ⬝ (u r d n ⬝ k ⬝ a) ⬝ b

theorem code {r : Row} (shape : Shape r) (d : Row) (f : T n) :
    Code (u r d n ⬝ k ⬝ f) := by
  intro h
  obtain ⟨c,eq⟩ := shape (tower 2) f h
  have q := fire r d k f h onK
  change Conv _ (sub (slots (tower 2) f h) r.term) at q
  rw [eq] at q
  refine ⟨iter (h ⬝ h) (tower 2) 3,iter (h ⬝ h ⬝ h) f 2,h ⬝ h ⬝ h ⬝ h ⬝ f,c,h,q.trans ?_⟩
  exact .ap (.ap (.ap (.ap (.ap (.ap (.refl h) (PackedCode.delay 12))
    (.refl _)) (.refl _)) (.refl _)) (.refl _)) (.refl _)

theorem value {r : Row} (shape : Shape r) (d : Row) (f : T n) :
    Conv (decode T.ap (u r d n ⬝ k ⬝ f)) f := by
  have p := PackedCode.self (code shape d f)
  refine (Conv.ap (.refl _) p).trans ?_
  obtain ⟨c,eq⟩ := shape (tower 2) f (tower 3)
  have q := fire r d k f (tower 3) onK
  change Conv _ (sub (slots (tower 2) f (tower 3)) r.term) at q
  rw [eq] at q
  exact q.trans (PackedCode.fourth _ _ _ _ _)

theorem apply_pair {r : Row} (shape : Shape r) (d : Row) (a b h : T n) :
    Conv (pair r d a b ⬝ h) (sub (slots a b h) r.term) := by
  refine (fire r d _ b h (onCode (PackedCode.self (code shape d a)))).trans ?_
  apply Force.body_ext
  intro i
  match i with
  | none | some none => exact .refl _
  | some (some none) => exact value shape d a

theorem left {r : Row} (shape : Shape r) (d : Row) (a b : T n) :
    Conv (pair r d a b ⬝ (k ⬝ k)) a := by
  let s : T n := k ⬝ k
  let v := s ⬝ s
  let y := v ⬝ (v ⬝ (v ⬝ a))
  obtain ⟨c,eq⟩ := shape a b s
  have p := apply_pair shape d a b s
  rw [eq] at p
  let t := iter (a ⬝ a ⬝ a) a 12
  let w := s ⬝ s ⬝ s
  let z := iter w b 2
  let o := (w ⬝ s) ⬝ b
  have first : Conv (s ⬝ t ⬝ y ⬝ z) y :=
    (.trans (.ap (.ap (k_two k t) (.refl y)) (.refl z)) (k_two _ _))
  have eat (p q : T n) : Conv (v ⬝ p ⬝ q) p :=
    (.trans (.ap (.ap (k_two k s) (.refl _)) (.refl _)) (k_two _ _))
  exact p.trans ((Conv.ap (.ap (.ap first (.refl o)) (.refl c)) (.refl s)).trans
    ((Conv.ap (.ap (eat (v ⬝ (v ⬝ a)) o) (.refl c)) (.refl s)).trans
      ((Conv.ap (eat (v ⬝ a) c) (.refl s)).trans (eat a s))))

theorem right {r : Row} (shape : Shape r) (d : Row) (a b : T n) :
    Conv (pair r d a b ⬝ (k ⬝ (k ⬝ k))) b := by
  let s : T n := k ⬝ (k ⬝ k)
  obtain ⟨c,eq⟩ := shape a b s
  have p := apply_pair shape d a b s
  rw [eq] at p
  let v := s ⬝ s ⬝ s
  let t := iter (a ⬝ a ⬝ a) a 12
  let y := iter (s ⬝ s) a 3
  let z := v ⬝ (v ⬝ b)
  let o := (v ⬝ s) ⬝ b
  have get (p q r w : T n) : Conv (s ⬝ p ⬝ q ⬝ r ⬝ w) r :=
    (Conv.ap (.ap (.ap (k_two (k ⬝ k) p) (.refl q)) (.refl r)) (.refl w)).trans
      ((Conv.ap (.ap (k_two k q) (.refl r)) (.refl w)).trans (k_two r w))
  exact p.trans ((Conv.ap (.ap (get t y z o) (.refl c)) (.refl s)).trans
    ((Conv.ap (get s s (v ⬝ b) c) (.refl s)).trans (get s s b s)))

def lit (r d : Row) : Env := args K.term (Rule.term ⟨3,PackedSwitch.body r d⟩)

def pack (r d : Row) (f g : T n) := pair r d (u r d n) (pair r d f g)

theorem unpack {r : Row} (shape : Shape r) (a : Row) (f g : T n) :
    Conv (sub (args k (pack r (checker a) f g)) (lam (checker a).term))
      (sub (cons g (cons f (args k (u r (checker a) n)))) (lam (j a).term)) := by
  let d := checker a
  let G := u r d n
  let b := pack r d f g
  have values (i : V 4) :
      Conv (RankPack.fields (args k b) i) (cons g (cons f (args k G)) i) := by
    have q := right shape d G (pair r d f g)
    match i with
    | none => exact (Conv.ap q (.refl _)).trans (right shape d f g)
    | some none => exact (Conv.ap q (.refl _)).trans (left shape d f g)
    | some (some none) => exact left shape d _ _
    | some (some (some none)) => exact .refl _
  rw [sub,sub,checker,RankPack.packed]
  refine .lam (Force.body_ext _ ?_)
  intro i
  cases i with
  | none => exact .refl _
  | some i =>
    have h := conv_substitute (values i) (fun i : V n => var (n := n+1) (some i))
    erw [sub_renaming (n := n+1) _ some,sub_renaming (n := n+1) _ some] at h
    exact h

theorem ready {r a : Row} (shape : Shape r)
    (eq : Conv (sub (lit r (checker a)) (lam (lam (lam (j a).term)))) S.term) :
    Complete (input r (checker a)) := by
  let d := checker a
  let B := input r d
  apply RankOpen.enough (.tail _ (.head _))
  intro n f g bf bg
  have kt : Tree B (k : T n) := .atom (.tail _ (.head _))
  have gt : Tree B (u r d n) := .atom (.head _)
  have mk {x y : T n} (l : Tree B x) (s : Tree B y) : Tree B (pair r d x y) :=
    .ap (.ap gt (.ap (.ap gt kt) l)) s
  have packed : Tree B (pack r d f g) := mk gt (mk bf bg)
  refine ⟨_,.ap (.ap gt (.ap kt kt)) packed,
    (check r d _).trans ((unpack shape a f g).trans ?_)⟩
  have lift := conv_substitute eq (n := n) Empty.elim
  erw [sub_sub] at lift
  have e : (fun i => sub (n := n) Empty.elim (lit r d i)) = args k (u r d n) := by
    funext i
    match i with
    | none | some none => rfl
  rw [e] at lift
  let σ := args k (u r d n)
  let t := lam (j a).term
  have expose := (Conv.ap (Conv.beta (lam t) f σ) (.refl g)).trans
    (Conv.beta t g (cons f σ))
  exact expose.symm.trans ((Conv.ap (.ap lift (.refl f)) (.refl g)).trans (s_two f g))

end FrontierResearch.PackedActual
