module

public import Proof.go_etcd_io.etcd.server.v3.auth.AdminBatch
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthSessionStoreLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVAuthModelDefs

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.auth auth go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
    {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]
    [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

namespace authReal

theorem adminBatchAt_session
    (be : GoInterface) (M : AuthMode) (P : IProp GF) (f : GoFunc)
    (T Wb Pre Q Post : IProp GF) (Pr : backend.Data → IProp GF)
    (BL : Loc → backend.RView → IProp GF) (commit : Bool := true) :
    batchSessionAt be M P f T Wb Pr BL ⊢
    adminBatchAt be M T Wb Pre (mvcc.api.hookRun P f Pre Q BL) iprop(True) Post (sessionClose P Q Post Pr) commit := by
  iintro Hbe
  iunfold batchSessionAt at Hbe
  icases Hbe with ⟨%bi, %hb, #HB⟩
  iunfold adminBatchAt
  iexists bi
  isplitr
  · ipureintro; exact hb
  iintro !> %Φ !> _ HΦ
  iapply HB $$ %Φ []
  · itrivial
  inext
  iintro %tx ⟨%ti, %ht, %Lk, %Sw, #Hsess⟩
  iapply HΦ
  iexists ti
  isplitr
  · ipureintro; exact ht
  iexists (Lk Q), Sw
  iunfold batchSession at Hsess
  icases Hsess with ⟨#HL, #Hops, #HU⟩
  isplitr
  · iintro !> %hs %Φ !> ⟨Hpre, Hstart, HT, Hown⟩ HΦ
    iapply HL $$ %Pre %Q %Φ [$Hpre $Hstart $HT]
    inext
    iintro ⟨%st, Hlk, Hsw, HI⟩
    ihave ⟨Hown, %hl⟩ := authOwn_lockI_join M hs st $$ Hown HI
    iapply HΦ
    iexists st
    iframe Hlk Hsw Hown
    ipureintro; exact hl
  isplitr
  · iapply Hops
  isplitr
  · split
    rotate_left
    · itrivial
    iunfold adminCommit
    iintro !> %st %R %sta %hs %st0 %Φ !> ⟨#Hpkg, #Hinv, Hlk, Hown, #Hcn, %h⟩ HΦ
    ihave Hops := Hops $$ %Q
    iunfold batchOps at Hops
    icases Hops with ⟨-, -, -, -, -, -, #Hsave, -⟩
    iapply (auth.authStore.commitRevision.wp_proofSave auth.authStore.Revision.wp_proof
      st R M ti (Lk Q) sta iprop(True) hs st0 (fun _ _ => iprop(True)))
      $$ %Φ [$Hpkg $Hinv $Hlk $Hown $Hcn] HΦ
    isplitr
    · iunfold saveRevisionOp; iexact Hsave
    isplitr
    · iapply saveRevRb_true
    ipureintro; exact h
  iintro !> %st %hs %w %Φ !> ⟨Hlk, Hsw, Hown, %hl, Hclose, Hw1, Hw2⟩ HΦ
  ihave ⟨Hown, HI⟩ := authOwnF_lockI_split M hs st hl $$ Hown
  iapply HU $$ %st %Q %Post %w %Φ [$Hlk $Hclose $Hsw $HI $Hw1 $Hw2]
  inext
  iintro ⟨Hpost, HT⟩
  iapply HΦ
  iframe

theorem session_finish (γa : AuthNames) (hs : List AuthState) (rel : StepRel)
    (P Q Post : IProp GF) (Pr : backend.Data → IProp GF) (final : AuthState)
    (hf : ∀ x o, hs.getLast? = some x → rel x o → outState x o = final) :
    sessionClose P Q Post Pr final ⊢ finishStep (.on γa) hs rel (sessionClose P Q Post Pr) := by
  iintro Hclose
  iunfold finishStep
  iintro %x %o %s %h
  obtain ⟨hx, ho, hs'⟩ := h
  have he : s = outState x o := by
    simp only [histLast] at hx hs'
    cases o <;> simp [outState, histAfter, hx] at hs' ⊢ <;> exact hs'.symm
  rw [he, hf x o hx ho]
  iexact Hclose

end authReal

end Perennial.EtcdGrove
