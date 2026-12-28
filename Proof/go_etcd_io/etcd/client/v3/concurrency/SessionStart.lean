/- Lease operations used to start a session. Neither operation requires revocation rights. -/
module

public import Proof.go_etcd_io.etcd.client.v3.concurrency.InvSession

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.concurrency
open Iris Iris.BI Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.concurrency.Assumptions]

/-- NewSession uses the ID of a successful Grant and drains the KeepAlive channel. -/
def sessionStartOps (l : GoInterfaceOk) : IProp GF :=
  iprop(
    (□ ∀ (ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF)) (ttl : w64),
      {{ levelTok 0 ∗ context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx }}
        (App (App (Val #(methods l.ty go!"Grant" l.v)) (Val #(GoInterface.ok ctx))) (Val #ttl))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ (
          ⌜err ≠ GoInterface.nil⌝ ∨
          (⌜err = GoInterface.nil⌝ ∗ ∃ id : w64,
            structFieldRef go_etcd_io.etcd.client.v3.LeaseGrantResponse go!"ID" resp ↦□ id ∗
            ⌜id ≠ W64 0⌝)) }}) ∗
    (□ ∀ (ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF)) (id : w64),
      {{ context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx }}
        (App (App (Val #(methods l.ty go!"KeepAlive" l.v)) (Val #(GoInterface.ok ctx))) (Val #id))
      {{ (ch : Loc) (err : GoInterface), RET (PairV #ch #err);
          ⌜err ≠ GoInterface.nil⌝ ∨
          (⌜err = GoInterface.nil⌝ ∗ ∃ γ : ChanNames, isChanAny γ ch) }}))

instance sessionStartOps_persistent (l : GoInterfaceOk) :
    Persistent (sessionStartOps (GF := GF) l) := by
  unfold sessionStartOps; infer_instance

def sessionStartClient (cl : Loc) (cctx : GoInterface) : IProp GF :=
  iprop(∃ l : GoInterfaceOk,
    structFieldRef go_etcd_io.etcd.client.v3.Client go!"ctx" cl ↦□ cctx ∗ isClientLogger cl ∗
    structFieldRef go_etcd_io.etcd.client.v3.Client go!"Lease" cl ↦□ GoInterface.ok l ∗
    sessionStartOps l)

instance sessionStartClient_persistent (cl : Loc) (cctx : GoInterface) :
    Persistent (sessionStartClient (GF := GF) cl cctx) := by
  unfold sessionStartClient; infer_instance

theorem sessionStartClient_of_full [EM : EtcdModel GF] (cl : Loc) (cctx : GoInterface) :
    isEtcdSessionClient (GF := GF) cl cctx ⊢ sessionStartClient cl cctx := by
  unfold isEtcdSessionClient isEtcdLeaseClient sessionStartClient
  iintro ⟨#Hc, ⟨%l, #Hlf, #Hl⟩, #Hlg⟩
  iexists l
  iframe Hc Hlf Hlg
  iunfold isEtcdLease at Hl
  icases Hl with ⟨#HG, #HKA, -⟩
  unfold sessionStartOps
  iframe HKA
  iintro !> %ctx %cs %ttl %Φ !> Hpre HΦ
  ihave #Hg := HG $$ %ctx %cs %ttl
  iapply Hg $$ Hpre [HΦ]
  inext
  iintro %resp %err ⟨Hlt, Hres⟩
  iapply HΦ
  iframe Hlt
  icases Hres with (%He | ⟨%He, %id, %h, %r, #Hid, %Hnz, -⟩)
  · ileft; ipureintro; exact He
  iright
  isplitr
  · ipureintro; exact He
  iexists id
  iframe Hid
  ipureintro; exact Hnz

/-- A client whose lease may be used in full starts a session, and closes it. -/
theorem sessionClient_of_full [EM : EtcdModel GF] (cl : Loc) (cctx : GoInterface) :
    isEtcdSessionClient (GF := GF) cl cctx ⊢ sessionStartClient cl cctx ∗ sessionRevokeReady cl := by
  iintro #H
  isplitl []
  · iapply sessionStartClient_of_full $$ H
  iunfold isEtcdSessionClient at H
  icases H with ⟨-, #Hl, -⟩
  unfold sessionRevokeReady
  iintro !> %id -
  iexact Hl

end Perennial.EtcdGrove.concurrency
