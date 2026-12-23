/-
Snapshot reads forward the exact bytes from the pipe. The client's ContextError
may replace a non-nil error with an etcd error or a context error. Neither
replacement can be io.EOF, so an EOF still carries the pipe's receipt.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.SnapshotPublishLinked
public import Proof.go_etcd_io.etcd.client.v3.ErrorsNewOk
public import Proof.go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Init

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProofMode backend.SnapshotPipe
open go_etcd_io.etcd.cache.v3 (statusErrOk stTypedErr stTypedErr_deadline)
open _root_.Perennial.io (PipeReader)
open _root_.Perennial.go_etcd_io.etcd.client.v3 (snapshotReadCloser)
open _root_.Perennial.go_etcd_io.etcd.api.v3.v3rpc.rpctypes (EtcdError)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [sem_client : go_etcd_io.etcd.client.v3.Assumptions]

/-- A context error cannot supply the EOF sentinel. In the canceled case compare
the actual errorString cells, not the return values of two Error method specs. -/
private theorem ctx_not_eof (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.io ∗ context.isCtxErr err ∗ eofIs err ⊢ False := by
  iintro ⟨#Hio, #Hctx, #Heof⟩
  ihave #Ha := _root_.Perennial.io.eof_of_init $$ Hio
  iunfold _root_.Perennial.errors.newVar at Ha
  icases Ha with ⟨%x, #Hg, #Hmsg, -⟩
  iunfold eofIs at Heof
  icombine Heof Hg gives %he
  iunfold context.isCtxErr at Hctx
  icases Hctx with (⟨-, %y, %hy, #Hy⟩ | ⟨-, %hy⟩)
  · ihave %hne := _root_.Perennial.errors.errorString_ne x y _ _ (by decide) $$ Hmsg Hy
    have h := he.symm.trans hy
    unfold interface.mkOk at h
    injection h with h
    injection h with _ h
    exact (hne (go.intoVal_inj h)).elim
  · have h := he.symm.trans hy
    unfold interface.mkOk at h
    injection h with h
    injection h with h _
    exact (_root_.Perennial.context.deadlineExceededError_ne_ptr _ h.symm).elim

private theorem ctx_status (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗ context.isCtxErr err ⊢ statusErrOk err := by
  iintro ⟨#Hp, #He⟩
  iunfold context.isCtxErr at He
  icases He with (⟨-, %x, %hx, #Hcell⟩ | ⟨#Hed', %h⟩)
  · subst hx
    iapply errStr_statusErrOk x (go!"context canceled")
    iintro !> %Φ HΦ
    rw [method_unfold]
    wp_auto
    iexact HΦ
  ihave ⟨-, #HD⟩ := ContextReadErrs.errs_strong $$ Hp
  ihave ⟨-, #HD2⟩ := ContextErrsClient.errs $$ Hp
  icases HD with ⟨%ed, #Hed, %Hld, #Hmd⟩
  iunfold ctxErrTyOk at HD2
  icases HD2 with ⟨%ed2, #Hed2, %Htd⟩
  icombine Hed Hed2 gives %Heqd
  cases Heqd
  icombine Hed Hed' gives %he
  subst he
  have hTd : ed.ty ∈ clientErrTys := by
    cases ed; simp only [interface.mkOk, GoInterface.ok.injEq, GoInterfaceOk.mk.injEq] at h
    simp [clientErrTys, h.1]
  have hstd : stTypedErr ed := by
    cases ed; simp only [interface.mkOk, GoInterface.ok.injEq, GoInterfaceOk.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h; subst h1 h2; exact stTypedErr_deadline
  ihave ⟨-, #Hsd⟩ := client.clientErr_statusErrOk_of_leaf ed Hld.1 Hld.2.1 Htd.1 Htd.2
    rpctypesEtcdError_asTarget hTd Hld.2.2.2.2.2.1 Hld.2.2.2.2.2.2 hstd $$ Hmd
  iexact Hsd

private theorem ctx_onEOF (err : GoInterface) (P : IProp GF) (r : List w8) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗ isPkgInit pkg_id.io ∗ context.isCtxErr err ⊢
      io.errAt (fun _ => onEOF P) r err := by
  iintro ⟨#Hp, #Hio, #He⟩
  ihave #Hs := ctx_status err $$ [$Hp $He]
  ihave #H : onEOF P err $$ []
  · iunfold onEOF
    iframe Hs
    iintro !> #Heof
    iexfalso
    iapply ctx_not_eof err $$ [$Hio $He $Heof]
  ihave Hread := onEOF_readErr P err $$ H
  iExactEq Hread
  rfl

variable [HasExt reflectExt]

/-- Unlike the general client error spec, retain the implication from a
returned EOF to the evidence accompanying the input EOF. -/
theorem ContextError.wp_proofSnapshot (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (err : GoInterface) (P : IProp GF) (r : List w8) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
       context.isContext ci cd ∗ io.errAt (fun _ => onEOF P) r err }}
      (App (App (Val (@! go_etcd_io.etcd.client.v3.ContextError)) (Val #(GoInterface.ok ci)))
        (Val #err))
    {{ (e : GoInterface), RET #e; io.errAt (fun _ => onEOF P) r e }} := by
  wp_start as ⟨#Hctx, #He⟩
  cases err with
  | nil =>
    wp_auto
    iapply HΦ
    iexact He
  | ok ei =>
    ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
    · iPkgInit
    ihave #Hp : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
    · iPkgInit
    iunfold io.errAt at He
    icases He with ⟨(%hn | #Hon), -⟩
    · cases hn
    iunfold onEOF at Hon
    icases Hon with ⟨#Hse, #Hreceipt⟩
    ihave ⟨%m, #Hm⟩ := go_etcd_io.etcd.cache.v3.statusErrOk_descIs _ $$ Hse
    wp_auto
    wp_apply client.rpctypes.wp_Error (GoInterface.ok ei) m $$ [$Hse $Hm]
      as %err1 ⟨%Hne1, #Hse1, -, -, -, -, %Hrm, -⟩
    · ipureintro; simp
    obtain ⟨e1, rfl⟩ : ∃ e1, err1 = GoInterface.ok e1 := by
      cases err1 with
      | nil => exact absurd rfl Hne1
      | ok e => exact ⟨e, rfl⟩
    ihave #Hret : io.errAt (fun _ => onEOF P) r (GoInterface.ok e1) $$ []
    · ihave #H : onEOF P (GoInterface.ok e1) $$ []
      · iunfold onEOF
        iframe Hse1
        iintro !> #Heof
        rcases Hrm with h | ⟨x, hx, -⟩
        · rw [h]
          iapply Hreceipt $$ Heof
        ihave #Ha := _root_.Perennial.io.eof_of_init $$ Hio
        iunfold _root_.Perennial.errors.newVar at Ha
        icases Ha with ⟨%y, #Hg, -⟩
        iunfold eofIs at Heof
        icombine Heof Hg gives %he
        have h := hx.symm.trans he
        unfold interface.mkOk at h
        injection h with h
        injection h with h _
        unfold EtcdError.ty at h
        cases h
      ihave Hread := onEOF_readErr P _ $$ H
      iExactEq Hread
      rfl
    ihave #Hty := Hse1
    iunfold statusErrOk at Hty
    icases Hty $$ %e1 %rfl with ⟨-, %Hleaf, -, -, %Ht⟩
    have Htyped : errors.AsTypeTyped EtcdError EtcdError.ty e1 := by
      unfold errors.AsTypeTyped
      have hu : underlying EtcdError.ty = EtcdError.underlying := go.is_underlying
      rw [hu]
      simp only [go.isInterfaceType]
      intro h
      obtain ⟨x, hx⟩ := Ht.1.1 h
      exact ⟨x, hx.symm⟩
    ihave #Htree := errors.isErrorTree_leaf (GF := GF) e1 Hleaf Htyped
    wp_apply errors.wp_AsType (T' := EtcdError) (T := EtcdError.ty) (· = GoInterface.ok e1)
        (GoInterface.ok e1) $$ [$Htree] as %v' %b -
    · ipureintro; rfl
    cases b
    · wp_auto
      ihave #Hst : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.status $$ []
      · iPkgInit
      ihave ⟨%m1, #Hm1⟩ := go_etcd_io.etcd.cache.v3.statusErrOk_descIs _ $$ Hse1
      ihave ⟨%cFE, #HcFE⟩ := go_etcd_io.etcd.cache.v3.statusErrOk_code _ $$ Hse1
      wp_apply client.status.wp_FromError (GoInterface.ok e1) m1 cFE $$ [$Hst $Hse1 $Hm1 $HcFE]
        as %sv %okv ⟨-, #HCode, -⟩
      cases okv
      · wp_auto
        iapply HΦ; iexact Hret
      · wp_auto
        wp_apply HCode
        unfold context.isContext context.isContextDef
        icases Hctx with ⟨-, -, #HErr, -, #HErrDone, -⟩
        wp_if_destruct
        rotate_left
        wp_if_destruct
        rotate_left
        · iapply HΦ; iexact Hret
        all_goals
          wp_apply HErr $$ %Broadcast.Pending as %e2 He2 -
          cases e2 with
          | nil =>
            wp_auto
            iapply HΦ; iexact Hret
          | ok e2 =>
            simp only [reduceCtorEq, ↓reduceIte]
            icases He2 with ⟨-, Hdone⟩
            wp_auto
            wp_apply HErrDone $$ [Hdone] as %e3 - #He3 -
            · iexact Hdone
            iapply HΦ
            iapply ctx_onEOF e3 P r $$ [$Hp $Hio $He3]
    · wp_auto
      iapply HΦ; iexact Hret

/-- The wrapper preserves the byte cursor, the unread suffix of the caller's
buffer, and the evidence that must accompany any returned EOF. -/
theorem snapshotReadCloser.Read.wp_proofStream (rc pr : Loc) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (S : List w8 → IProp GF) (P : IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      rc.[snapshotReadCloser, go!"ctx"] ↦□ (GoInterface.ok ci) ∗
      rc.[snapshotReadCloser, go!"ReadCloser"] ↦□
        interface.mkOk (go.GoType.PointerType PipeReader.ty) #pr ∗
      context.isContext ci cd ∗
      io.readerStream ⟨go.GoType.PointerType PipeReader.ty, #pr⟩ S (fun _ => onEOF P) ⊢
      io.readerStream ⟨go.GoType.PointerType snapshotReadCloser.ty, #rc⟩ S (fun _ => onEOF P) := by
  iintro ⟨#Hpkg, #Hctxf, #Hrf, #Hctx, #Hr⟩
  iunfold io.readerStream
  iintro !> %r %p %xs
  dsimp only
  wp_start as ⟨%h, HS, Hb⟩
  wp_auto
  iunfold io.readerStream at Hr
  wp_apply Hr $$ %r %p %xs [HS Hb] as %n %err ⟨%ys, %hy, #He, Hb, HS⟩
  · iframe HS Hb
    ipureintro; exact h
  try wp_auto
  wp_apply ContextError.wp_proofSnapshot ci cd err P (r ++ ys) $$ [$Hpkg $Hctx $He] as %e #He'
  try wp_auto
  iapply HΦ
  iexists ys
  iframe He' Hb HS
  ipureintro; exact hy

end Perennial.EtcdGrove
