import FrontierResearch.SingleLinked1215Choice

/-! Separate the names in a stack from those in the operator. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}


/-- Change individual inert names arbitrarily. -/
inductive Rename : Raw → Raw → Prop
  | k : Rename .k .k
  | u : Rename .u .u
  | name {i j : V 2} : Rename (.name i) (.name j)
  | pair {x y v w : Raw} : Rename x y → Rename v w → Rename (x ⋄ v) (y ⋄ w)

inductive Renamed : List Raw → List Raw → Prop
  | nil : Renamed [] []
  | cons {x y : Raw} {e l : List Raw} : Rename x y → Renamed e l → Renamed (x::e) (y::l)

theorem static (p : Raw) : Rename p p := by
  induction p with
  | k => exact .k
  | u => exact .u
  | name => exact .name
  | ap _ _ x y => exact .pair x y

theorem renStep (d : Step rule p q) (v : Rename p t) :
    ∃ w, Step rule t w ∧ Rename q w := by
  induction d generalizing t with
  | left d ih =>
    cases v with
    | pair x y =>
      obtain ⟨_,s,g⟩ := ih x
      exact ⟨_,.left s,.pair g y⟩
  | k =>
    cases v with
    | pair f _ =>
      cases f with
      | pair h z => cases h;exact ⟨_,.k,z⟩
  | u =>
    cases v with
    | pair f z =>
      cases f with
      | pair g b =>
        cases g with
        | pair h a => cases h;exact ⟨_,fire,.pair (.pair b (.pair a z)) (.pair z (.pair z z))⟩

variable {e' : List Raw} {p' x' : Raw}

/-- The output list can change its names, while the cost and
selected position are kept. -/
theorem renPass (u : Pass rule p x e r i) (v : Rename p p') (d : Rename x x')
    (h : Renamed e e') : ∃ s, Pass rule p' x' e' s i ∧ Renamed r s := by
  induction i using Nat.strongRecOn generalizing p x e r p' x' e' with
  | ind i ih =>
    cases casesPass u with
    | step st f =>
      obtain ⟨_,st',t⟩ := renStep st v
      obtain ⟨_,w,l⟩ := ih _ (by omega) f t d h
      exact ⟨_,.step st' w,l⟩
    | k =>
      cases v
      cases h with | cons _ l => exact ⟨_,.k,l⟩
    | u f =>
      cases v
      cases h with
      | cons y h =>
        cases h with
        | cons z h =>
          obtain ⟨_,f',b⟩ := ih _ (by omega) f y (.pair d z) (.cons (.pair z (.pair z z)) h)
          exact ⟨_,.u (.left (.right f' (.left .here))),.cons z b⟩
    | one =>
      cases v with
      | pair q a =>
        cases q
        cases h with
        | cons z h => exact ⟨_,.one (.left (.left .here)),.cons (.pair a z) (.cons (.pair z (.pair z z)) h)⟩
    | inner f g =>
      cases v with
      | pair q b =>
        cases q with
        | pair tag a =>
          cases tag
          obtain ⟨_,f',h'⟩ := ih _ (by omega) f b (.pair a d) (.cons (.pair d (.pair d d)) h)
          obtain ⟨_,g',l⟩ := ih _ (by omega) g a d h'
          exact ⟨_,.two (.left (.right f' (.right g' .here))),l⟩
    | endBlock f w =>
      cases v with
      | pair q b =>
        cases q with
        | pair tag a =>
          cases tag
          have qd := Rename.pair d d
          obtain ⟨_,f',h'⟩ := ih _ (by omega) f (.pair b (.pair a d)) (.pair d qd) h
          cases w with
          | left w =>
            cases w
            exact ⟨_,.two (.right f' (.left .here)),.cons qd h'⟩
          | right g w =>
            obtain ⟨_,g',h''⟩ := ih _ (by omega) g d qd h'
            cases w with
            | left w =>
              cases w
              exact ⟨_,.two (.right f' (.right g' (.left .here))),.cons d h''⟩
            | right k w =>
              cases w
              obtain ⟨_,k',l⟩ := ih _ (by omega) k d d h''
              exact ⟨_,.two (.right f' (.right g' (.right k' .here))),l⟩


theorem renAct (v : On rule p e i) (h : Renamed e l) : On rule p l i := by
  induction v generalizing l with
  | hit len =>
    cases h with
    | nil => exact .hit rfl
    | cons => simp at len
  | left _ ih => exact .left (ih (.cons (static _) h))
  | right f _ ih =>
    obtain ⟨_,g,a⟩ := renPass f (static _) (static _) h
    exact .right g (ih a)

theorem hideNames (p : Raw) : ∃ q, Rename p q ∧ old q := by
  induction p with
  | k => exact ⟨_,.k,True.intro⟩
  | u => exact ⟨_,.u,True.intro⟩
  | name => exact ⟨F,.name,fun e => nomatch e⟩
  | ap _ _ x y =>
    obtain ⟨_,g,h⟩ := x
    obtain ⟨_,d,k⟩ := y
    exact ⟨_,.pair g d,h,k⟩

theorem hideStack (e : List Raw) : ∃ l, Renamed e l ∧ Every old l := by
  induction e with
  | nil => exact ⟨_,.nil,nil _⟩
  | cons v _ ih =>
    obtain ⟨_,g,h⟩ := hideNames v
    obtain ⟨_,d,k⟩ := ih
    exact ⟨_,.cons g d,SingleExtract.push h k⟩

theorem hideExternal (a : On rule p e n) : ∃ l, Every old l ∧ On rule (stack p l) [] n := by
  obtain ⟨_,g,h⟩ := hideStack e
  exact ⟨_,h,SingleTwinSim.pack (renAct a g)⟩

end FrontierResearch.SingleLinked1215
