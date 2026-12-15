module

public import Proof.go_etcd_io.etcd.server.v3.auth.BatchOps
public import Proof.go_etcd_io.etcd.server.v3.auth.LatestTie
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__commitRevision

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.auth auth go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
    {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]
    [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

namespace auth

/-- A single caller's authorization to release the lock at the state justified
by its step on the latest history. No other operation can use this close. -/
def finishStep (M : AuthMode) (hs : List AuthState) (rel : StepRel)
    (Close : AuthState → IProp GF) : IProp GF :=
  iprop(∀ (x : AuthState) (o : Outcome) (s : AuthState),
    ⌜histLast M hs x ∧ rel x o ∧ histLast M (histAfter hs o) s⌝ -∗ Close s)

/-- The same revision update can be implemented using the full transaction
contract or just its save-revision clause. -/
def adminCommit (ti : GoInterfaceOk) (M : AuthMode)
    (Lk : AuthState → IProp GF → IProp GF) (X : IProp GF) : IProp GF :=
  iprop(□ ∀ (st : Loc) (R : IProp GF) (sta : AuthState) (hs : List AuthState) (st0 : AuthState),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ authInv st R M ∗
        Lk sta X ∗ authOwnF M hs ∗ capNext M hs (bump sta) ∗
        ⌜histLast M hs st0 ∧ sta.revision = st0.revision ∧ sta.revision + 1 < 2 ^ 64 ∧
          (M.isOn = true → M ≠ .any → permKeysOk sta) ∧ (M.isOn = false → M ≠ .any → sta.enabled = false)⌝ }}
      (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"commitRevision"))
        (Val #(GoInterface.ok ti)))
    {{ RET #(); ∃ rev : Nat, ⌜revAfter M sta rev⌝ ∗ Lk { sta with revision := rev } X ∗
        authOwnF M (hs ++ [bump sta]) }})

/-- The transaction is selected once. Start is consumed by Lock, X indexes
the held resource, and Close is spent at Unlock. AuthEnable sets the
revision separately, so it requests no commitRevision clause. -/
def adminBatchAt (be : GoInterface) (M : AuthMode) (T Wb Pre Start X Post : IProp GF)
    (Close : AuthState → IProp GF) (commit : Bool := true) : IProp GF :=
  iprop(∃ bi : GoInterfaceOk, ⌜be = GoInterface.ok bi⌝ ∗
    □ ({{ True }} (App (Val #(methods bi.ty go!"BatchTx" bi.v)) (Val #()))
      {{ (tx : GoInterface), RET #tx; ∃ ti : GoInterfaceOk, ⌜tx = GoInterface.ok ti⌝ ∗
        ∃ (Lk : AuthState → IProp GF → IProp GF) (Sw : AuthSess → IProp GF),
          □ (∀ hs : List AuthState,
            {{ Pre ∗ Start ∗ T ∗ authOwn M hs }}
              (App (Val #(methods ti.ty go!"Lock" ti.v)) (Val #()))
            {{ RET #(); ∃ st : AuthState, Lk st X ∗ Sw AuthSess.init ∗ authOwnF M hs ∗
                ⌜histLast M hs st⌝ }}) ∗
          authReal.batchOps ti Lk Sw (fun _ _ => iprop(True)) ∗
          (if commit then adminCommit ti M Lk X else iprop(True)) ∗
          □ (∀ (st : AuthState) (hs : List AuthState) (w : AuthSess),
            {{ Lk st X ∗ Sw w ∗ authOwnF M hs ∗ ⌜histLast M hs st⌝ ∗ Close st ∗ Wb ∗ Wb }}
              (App (Val #(methods ti.ty go!"Unlock" ti.v)) (Val #()))
            {{ RET #(); Post ∗ T ∗ authOwn M hs }}) }}))

def ordinaryStart (P : IProp GF) (f : GoFunc) (Pre Q Post : IProp GF)
    (BL : Loc → backend.RView → IProp GF) : IProp GF :=
  iprop(mvcc.api.hookRun P f Pre Q BL ∗ (Q ={⊤}=∗ P ∗ Post))

theorem adminBatchAt_ordinary
    (commit : Bool) (h_commitRevision : commit = true → auth.authStore.commitRevision.spec (GF := GF) (hG := hG))
    (be : GoInterface) (M : AuthMode) (P : IProp GF) (f : GoFunc)
    (T Wb Pre Q Post : IProp GF) (BL : Loc → backend.RView → IProp GF) :
    authWBackendOk be M P f T Wb (BL := BL) ⊢
    adminBatchAt be M T Wb Pre (ordinaryStart P f Pre Q Post BL) Post Post (fun _ => iprop(True)) commit := by
  iintro Hbe
  iunfold authWBackendOk at Hbe
  icases Hbe with ⟨%bi, %hb, #HB, -⟩
  iunfold adminBatchAt
  iexists bi
  isplitr
  · ipureintro; exact hb
  iintro !> %Φ !> _ HΦ
  iapply HB $$ %Φ []
  · itrivial
  inext
  iintro %tx Htx
  iunfold authBatchTxOk at Htx
  icases Htx with ⟨%ti, %ht, %Lk, %Sw, #HLk⟩
  iapply HΦ
  iexists ti
  isplitr
  · ipureintro; exact ht
  iexists Lk, Sw
  ihave #Hops := HLk
  iunfold authBatchTxLk at Hops
  icases Hops with ⟨#HL, #HRd, #HPU, #HDU, #HPR, #HDR, #HSE, #HSR, #HU, #HGUX, #HGRX⟩
  isplitr
  · iintro !> %hs %Φ !> ⟨Hpre, Hstart, HT, Hown⟩ HΦ
    iapply HL $$ %hs %Pre %Q %Post %Φ [Hpre Hstart HT Hown] HΦ
    iunfold srvApi.csContractA
    iunfold ordinaryStart at Hstart
    iframe
  isplitr
  · iunfold authReal.batchOps
    iframe HRd HPU HDU HPR HDR HSE HSR HGUX HGRX
  isplitr
  · split
    rotate_left
    · itrivial
    rename_i hc
    iunfold adminCommit
    iintro !> %st %R %sta %hs %st0 %Φ !> ⟨#Hpkg, #Hinv, Hlk, Hown, #Hcn, %h⟩ HΦ
    iapply (h_commitRevision hc st R M P f T Wb ti Lk Sw sta Post hs st0 BL (fun _ _ => iprop(True)))
      $$ %Φ [$Hpkg $Hinv $HLk $Hlk $Hown $Hcn] HΦ
    isplitr
    · iapply saveRevRb_true
    ipureintro; exact h
  iintro !> %st %hs %w %Φ !> ⟨Hlk, Hsw, Hown, %hl, -, Hw1, Hw2⟩ HΦ
  iapply HU $$ %st %Post %hs %w %Φ [$Hlk $Hsw $Hown $Hw1 $Hw2] HΦ
  ipureintro; exact hl

/-- A caller with the ordinary contract can lend the body its read-only
contract and recover the write contract for the same backend afterwards. -/
theorem ordinaryBatch
    (commit : Bool) (h_commitRevision : commit = true → auth.authStore.commitRevision.spec (GF := GF) (hG := hG))
    (st : Loc) (be : AuthBackend) (M : AuthMode) (P : IProp GF) (f : GoFunc)
    (T Wb Pre Q Post : IProp GF) (BL : Loc → backend.RView → IProp GF)
    (hs : List AuthState) (rel : StepRel) (b0 : Bool) (sc0 : AuthState) :
    authWRxB st M P f T Wb b0 sc0 be (BL := BL) ∗ srvApi.csContractA P f Pre Q Post BL ⊢
      authWRxU st M T b0 sc0 be ∗
      adminBatchAt be M T Wb Pre (ordinaryStart P f Pre Q Post BL) Post Post (fun _ => iprop(True)) commit ∗
      Pre ∗ ordinaryStart P f Pre Q Post BL ∗ finishStep M hs rel (fun _ => iprop(True)) ∗
      forceCommitAt be T Wb ∗
      ∀ (b : Bool) (sc : AuthState), authWRxU st M T b sc be -∗ authWRxB st M P f T Wb b sc be (BL := BL) := by
  iintro ⟨HWR, Hcs⟩
  iunfold authWRxB at HWR
  icases HWR with ⟨⟨Hbe, #Hbeok⟩, Hrest⟩
  ihave #Hgu := authGetUserOk_of_wbackendOk be M P f T Wb _ BL $$ Hbeok
  ihave HB := adminBatchAt_ordinary commit h_commitRevision be M P f T Wb Pre Q Post BL $$ Hbeok
  iframe HB
  isplitl [Hbe Hrest]
  · iunfold authWRxU; iframe Hbe Hgu Hrest
  iunfold srvApi.csContractA at Hcs
  icases Hcs with ⟨Hpre, Hstart⟩
  iframe Hpre
  isplitl [Hstart]
  · iunfold ordinaryStart; iexact Hstart
  isplitr
  · iunfold finishStep; iintro %x %o %s _; itrivial
  isplitr
  · iunfold forceCommitAt
    iunfold authWBackendOk at Hbeok
    icases Hbeok with ⟨%bi, %hb, -, #HFC, -⟩
    iintro !> %bi' %hbi
    have := GoInterface.ok.inj (hb.symm.trans hbi)
    subst bi'
    iexact HFC
  iintro %b %sc HWR
  iunfold authWRxU at HWR
  icases HWR with ⟨⟨Hbe, -⟩, Hrest⟩
  iunfold authWRxB; iframe Hbe Hbeok Hrest

end auth

end Perennial.EtcdGrove
