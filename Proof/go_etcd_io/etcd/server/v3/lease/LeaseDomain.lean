/- The marker of the most recent lease-map replacement. The lessor's
reader invariant keeps one half. A writer supplies the update of the
other half at the moment the new snapshot is appended. -/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.InvLessor

@[expose] public section
set_option linter.unusedSectionVars false

noncomputable section
namespace Perennial.EtcdGrove.lease
open Iris Iris.BI Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [go_etcd_io.etcd.server.v3.lease.Assumptions]

theorem tagAt_agree (γl δ δ' : GName) :
    tagAt (GF := GF) γl δ ∗ tagAt γl δ' ⊢ ⌜δ = δ'⌝ := by
  unfold tagAt tagPin
  iintro ⟨⟨%r, %t, #Hp, ⟨%u, %d, #Hk⟩, #H⟩, %r', %t', #Hp', ⟨%u', %d', #Hk'⟩, #H'⟩
  ihave %h := lessorPinR_agree γl r r' $$ [$Hp $Hp']
  subst r'
  ihave %h := dghostVar_agree _ _ _ _ _ $$ Hk Hk'
  cases h
  ihave %h := dghostVar_agree _ _ _ _ _ $$ H H'
  ipureintro; exact Option.some.inj h

theorem domainHalf_agree (γr : LessorRdNames) (b c : Nat) (M N : GMap w64 Loc) :
    domainHalf (GF := GF) γr b M ∗ domainHalf γr c N ⊢ ⌜(b, M) = (c, N)⌝ := by
  unfold domainHalf domainPin
  iintro ⟨⟨%d, ⟨%u, %t, #Hp⟩, H⟩, %d', ⟨%u', %t', #Hp'⟩, H'⟩
  ihave %h := dghostVar_agree _ _ _ _ _ $$ Hp Hp'
  cases h
  iapply dghostVar_agree _ _ _ _ _ $$ H H'

theorem domainHalf_update (γr : LessorRdNames) (b c : Nat) (M N : GMap w64 Loc) :
    domainHalf (GF := GF) γr b M ∗ domainHalf γr b M ==∗ domainHalf γr c N ∗ domainHalf γr c N := by
  unfold domainHalf domainPin
  iintro ⟨⟨%d, ⟨%u, %t, #Hp⟩, H⟩, %d', ⟨%u', %t', #Hp'⟩, H'⟩
  ihave %h := dghostVar_agree _ _ _ _ _ $$ Hp Hp'
  cases h
  imod dghostVar_update_halves (c, N) d _ _ $$ H H' with ⟨H, H'⟩
  imodintro
  isplitl [H] <;> iexists d <;> iframe <;> iexists u, t <;> iexact Hp

theorem domainRun_snoc (hs : List LSnap) (σ : LSnap) :
    domainRun (hs ++ [σ]) hs.length σ.1 := by
  refine ⟨by simp, ?_⟩
  intro i τ hi ht
  rw [List.getElem?_append_right hi, List.getElem?_singleton] at ht
  split at ht <;> simp_all

theorem domainRead_stutter (γr : LessorRdNames) (hs : List LSnap) (τ σ : LSnap)
    (ht : hs.getLast? = some τ) (he : σ.1 = τ.1) :
    domainRead (GF := GF) γr hs ⊢ domainRead γr (hs ++ [σ]) := by
  unfold domainRead
  iintro ⟨%b, %M, H, %h⟩
  iexists b, M; iframe H
  ipureintro
  obtain ⟨hb, h⟩ := h
  refine ⟨by simp; omega, ?_⟩
  intro i ω hi hw
  by_cases hlt : i < hs.length
  · rw [List.getElem?_append_left hlt] at hw
    exact h i ω hi hw
  rw [List.getLast?_eq_getElem?] at ht
  exact ((domainRun_snoc hs σ).2 i ω (Nat.le_of_not_gt hlt) hw).trans
    (he.trans (h _ τ (by omega) ht))

/-- The caller can atomically publish the snapshot with any additional
proof that it needs, before readers can observe the new lease map. -/
def domainStep (γl : GName) (L : List w64) (E : CoPset) (R : IProp GF) : IProp GF :=
  iprop(∀ (γr : LessorRdNames) (hs : List LSnap) (σ : LSnap),
    ⌜∀ id, id ∈ L ↔ (σ.1.lookup id).isSome⌝ -∗ lessorPinR γl γr -∗
    monoListLbOwn γr.1 hs -∗ domainRead γr hs ={E \ ↑lessorRdN}=∗
      domainRead γr (hs ++ [σ]) ∗ R)

theorem domainStep_raw (γl : GName) (L : List w64) (E : CoPset) :
    domainOwn (GF := GF) γl ⊢ domainStep γl L E (domainOwn γl) := by
  unfold domainOwn domainStep domainRead
  iintro ⟨%r, %b, %M, #Hp, H, Hr⟩ %γr %hs %σ - #Hp' - ⟨%c, %N, H', -⟩
  ihave %hr := lessorPinR_agree γl r γr $$ [$Hp $Hp']
  subst r
  ihave %he := domainHalf_agree γr b c M N $$ [H H']
  · iframe H H'
  cases he
  imod domainHalf_update γr b hs.length M σ.1 $$ [$H $H'] with ⟨H, H'⟩
  imodintro
  isplitl [H]
  · iexists hs.length, σ.1; iframe H
    ipureintro; exact domainRun_snoc hs σ
  iexists γr, hs.length, σ.1; iframe Hp H' Hr

/-- In the absence of a registered client the standalone writer updates
the marker itself. Otherwise it receives the client's atomic update. -/
def domainPost (D : Option (IProp GF)) (γl : GName) : IProp GF :=
  D.getD (domainOwn γl)

def domainPre (D : Option (IProp GF)) (γl : GName) (L : List w64) (ok : Prop) : IProp GF := by
  classical
  exact match D with
  | none => domainOwn γl
  | some R => if ok then domainStep γl L ⊤ R else R

theorem domainPre_ok (D : Option (IProp GF)) (γl : GName) (L : List w64) {ok : Prop} (h : ok) :
    domainPre D γl L ok ⊢ domainStep γl L ⊤ (domainPost D γl) := by
  cases D
  · exact domainStep_raw γl L ⊤
  simp [domainPre, domainPost, h]

theorem domainPre_err (D : Option (IProp GF)) (γl : GName) (L : List w64) {ok : Prop} (h : ¬ok) :
    domainPre D γl L ok ⊢ domainPost D γl := by
  cases D <;> simp [domainPre, domainPost, h]

def domainIn (D : Option (IProp GF)) (γl : GName) (L T : List w64) (ok : Prop) : IProp GF :=
  iprop(leaseHandles γl L ∗ domainPre D γl T ok)

def domainOut (D : Option (IProp GF)) (γl : GName) (L : List w64) : IProp GF :=
  iprop(leaseHandles γl L ∗ domainPost D γl)

theorem domainIn_none (γl : GName) (L T : List w64) (ok : Prop) :
    domainIn (GF := GF) none γl L T ok = leaseRevokers γl L := rfl

theorem domainOut_none (γl : GName) (L : List w64) :
    domainOut (GF := GF) none γl L = leaseRevokers γl L := rfl

theorem domainIn_err (D : Option (IProp GF)) (γl : GName) (L T : List w64) {ok : Prop} (h : ¬ok) :
    domainIn D γl L T ok ⊢ domainOut D γl L := by
  unfold domainIn domainOut
  exact sep_mono_right (domainPre_err D γl T h)

theorem domainIn_ok (D : Option (IProp GF)) (γl : GName) (L T : List w64) {ok : Prop} (h : ok) :
    domainIn D γl L T ok ⊢ leaseHandles γl L ∗ domainStep γl T ⊤ (domainPost D γl) := by
  unfold domainIn
  exact sep_mono_right (domainPre_ok D γl T h)

end Perennial.EtcdGrove.lease
