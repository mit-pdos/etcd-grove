/-
Resources for a snapshot RPC in one backend epoch. Both Backend calls borrow
the same reader slot and current-backend share. A separate reader resource
supplies the authorization check before the first Backend call.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Link
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MetaReadAnyBackend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Chain

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove.backend.SnapshotPipe
open Iris Iris.BI Iris.ProofMode
open go_etcd_io.etcd.server.v3.etcdserver
open _root_.Perennial.go_etcd_io.etcd.server.v3.storage

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- Each invocation returns the resource that pins the selected backend. -/
def getBackend (bg : GoInterfaceOk) (b : Loc) (R : IProp GF) : IProp GF :=
  iprop({{ R }} (App (Val #(methods bg.ty go!"Backend" bg.v)) (Val #()))
          {{ RET #(interface.mkOk (go.GoType.PointerType backend.backend.ty) #b); R }})

/-- `dq` is a share of the current-backend ghost variable. The argument
`A` is the caller's additional resource, which can lend the auth reader. -/
def access (s : Loc) (E : apply.AEnv GF) (d : mvcc.KBReal) (dq : DFrac) (A : IProp GF) :
    IProp GF :=
  iprop(srvBemuReaderAt s E.γbe E.γlv ∗ dghostVar E.γbe dq (bkKey d) ∗ A)

theorem getBackend_etcdServer [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
    (s : Loc) (E : apply.AEnv GF) (d : mvcc.KBReal)
    (dq : DFrac) (A : IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ⊢
      □ getBackend ⟨go.GoType.PointerType EtcdServer.ty, #s⟩ d.be (access s E d dq A) := by
  iintro #Hpkg
  iunfold getBackend
  iintro !> !> %Φ HR HΦ
  iunfold access at HR
  icases HR with ⟨Hbr, Hkey, HA⟩
  wp_apply (EtcdServer.wp_Backend s E.γbe E.γlv (some (dq, bkKey d))) $$ [Hbr Hkey]
    as %b ⟨Hbr, Hkey, %d', ⟨%Hb, %Hk⟩, -⟩
  · iframe #; iframe Hbr; iexact Hkey
  have hk : bkKey d = bkKey d' := Hk _ rfl
  have hbe : d'.be = d.be := (congrArg Prod.snd hk).symm
  subst Hb
  rw [hbe]
  iapply HΦ
  iunfold access
  iframe Hbr Hkey HA

omit srv_sem in
/-- Lift an auth reader loan through the service's backend and thread resources. -/
theorem access_rd (s : Loc) (E : apply.AEnv GF) (d : mvcc.KBReal)
    (dq : DFrac) (A : IProp GF) (qo : Qp) :
    apply.rdLend E A ⊢
      apply.rdLend E (iprop(threadTok ∗ mvcc.bkRT d.γB d.P d.be qo ∗ access s E d dq A)) := by
  unfold apply.rdLend access
  iintro #Hl !> ⟨Ht, Hrt, Hbr, Hg, HA⟩
  icases Hl $$ HA with ⟨Hrd, Hback⟩
  iframe Hrd
  iintro Hrd
  iframe Ht Hrt Hbr Hg
  iapply Hback $$ Hrd

theorem access_rd_call (s : Loc) (E : apply.AEnv GF) (d : mvcc.KBReal)
    (dq : DFrac) (γr : ReadNames) (c : w64) (qo : Qp) :
    ⊢ apply.rdLend E (iprop(threadTok ∗ mvcc.bkRT d.γB d.P d.be qo ∗
      access s E d dq (srvRdCall s E γr c))) := by
  iapply access_rd
  iunfold apply.rdLend
  iintro !> Hcall
  iapply srvRdCall_rd s E γr c $$ Hcall

omit srv_sem in
/-- In a session with the server's apply-thread backend resources, borrow
the current-backend quarter and the read transaction together. The same
backend is still current when the RPC hands them back. -/
theorem access_of_srvBeOwn (s : Loc) (E : apply.AEnv GF) (lw : GName) (A : IProp GF) :
    srvBeOwn s E lw ∗ srvBemuReaderAt s E.γbe E.γlv ∗ A ⊢
      ∃ d : mvcc.KBReal, ⌜E.BkTie = srvBkTie d⌝ ∗ srvBeRO d ∗
        mvcc.bkRT d.γB d.P d.be rdOpen ∗ access s E d (DFrac.own (1 : Qp).half.half) A ∗
        (mvcc.bkRT d.γB d.P d.be rdOpen ∗ access s E d (DFrac.own (1 : Qp).half.half) A -∗
          srvBeOwn s E lw ∗ srvBemuReaderAt s E.γbe E.γlv ∗ A) := by
  unfold srvBeOwn access apply.bkRT mvcc.bkRT
  iintro ⟨⟨%d, %Hd, Hbe, Hg, #Hro, Hpool, Hrt, Hlv, #Hsh, HQ⟩, Hbr, HA⟩
  iexists d
  isplitr
  · ipureintro; exact Hd
  iframe Hro Hrt Hbr Hg HA
  iintro ⟨Hrt, Hbr, Hg, HA⟩
  iframe Hbr HA
  iexists d
  iframe Hbe Hg Hro Hpool Hrt Hlv Hsh HQ
  ipureintro; exact Hd

/-- The same share identifies the backend whose snapshot consumes a write-back
token. One step receipt and a later credit suffice under the server's budget. -/
theorem access_pay (s : Loc) (E : apply.AEnv GF) (d : mvcc.KBReal)
    (dq : DFrac) (A : IProp GF) (γp : WTNames) :
    srvWTPool E γp ∗ ⧗ 1 ∗ £ 1 ∗ access s E d dq A ⊢
      |={⊤}=> wbTok d.γB ∗ access s E d dq A := by
  unfold access
  iintro ⟨#Hpool, Hr, Hlc, Hbr, Hkey, HA⟩
  imod srvWTPool_take_extra_d E γp d dq $$ Hpool Hr Hlc Hkey with ⟨Hwb, Hkey⟩
  imodintro
  iframe Hwb Hbr Hkey HA

/-- The metadata read borrows a slot from this backend's pool.
The handler returns that slot before the forced commit. -/
theorem access_meta [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
    (d : mvcc.KBReal) (qo : Qp) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗ srvBeRO d ⊢
    ∃ (gx : GName) (Pk : IProp GF) (Pr : Data → IProp GF),
      isBackend d.γB d.P (mvcc.api.mvccW gx) Pk d.be Pr ∗ rdPool d.γB d.P d.be ∗
      □ (∀ rt : Loc, bF go!"readTx" d.be ↦□ rt -∗
        metaReadTxAny ⟨go.GoType.PointerType backend.readTx.ty, #rt⟩
          (mvcc.bkRT d.γB d.P d.be qo)) := by
  iintro ⟨#Hbe, #Hsch, #Hro⟩
  iunfold srvBeRO at Hro
  icases Hro with ⟨%gx, %Pk, %Pr, #HB, #Hhv, #Hrdp, -, -, %Hci⟩
  iexists gx, Pk, Pr
  iframe HB Hrdp
  iintro !> %rt #Hrt
  iapply (bk_metaReadTxAny readTx.wp_RLock readTx.wp_RUnlock readTx.wp_UnsafeRange
    schema.bucket.wp_ID schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket
    d Hci.1 (mvcc.api.mvccW gx) Pk d.be rt qo Pr) $$ []
  iframe #

end Perennial.EtcdGrove.backend.SnapshotPipe
