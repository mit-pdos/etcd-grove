/-
`(*txn).Commit()` across machines, auth on, auth on, at the cluster view (F7, `notes/etcd-dist-f7.md`; proved 2026-12-10 (#92 authd stage A), formerly an interim trust-boundary axiom until #24's S2
client side: `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/TxnCommitOnDist.lean`). Moved from the drafts of `AuthViewDist.lean`, whose definitions it is
written in. Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthViewDist
public import Proof.go_etcd_io.etcd.client.v3.TxnModelDepth

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace authd

open Iris Iris.BI Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **`Txn_CommitOn_dist`: `(*txn).Commit()` across machines, auth on** (mirrors
`client.client_txn_on` at the cluster, in the form of `txn.Commit.spec` at a `kvClientAt`; linearizable only:
`txnServedLocally = false` in the read-only case). A read-only transaction's update is `□ AU` (resent at the
next endpoint on `Unavailable`), its success the member's check (`txnReadCheckedD`); a writing one's is
`writeAuD` (resent after a token refresh), its success the grant of `irrTxn` (`writeCheckedD`, nested
operations included). The error arm claims nothing. No revision lower bound for a writing transaction: the
in-process `etcdTxnSpecMW` gives one only with auth off; the bound was dropped while `kvRevLb` read the
auth-off model (2026-11-27, `notes/axiom-review/onrevlb-weakening.md`) and is not re-added (since N1b-2
`kvRevLb`'s `kvModel` is the fold from `srvAuthSt0`; re-adding waits for N5).

**Widened before approval** (F7 S5, 2026-11-26, the lead's approval #50 07:36Z; reviewed SOUND,
`notes/axiom-review/f7-txn-review.md`, with Go tests in `notes/axiom-review/f7-txn-gotest/`): the write
arm admits a leased transaction in the revocable lease mode, `txn.txnPlain … ∨ (Γ.kv.lm = .revocable ∧ txnPlainL …)`,
as `KV_PutOn_dist`'s `leaseID = 0 ∨ Γ.kv.lm = .revocable` and the in-process `client.txnUpdAtOn` (`RunAuthLease`'s
leased transactions; a weaker premise, callers unaffected).

**Narrowed 2026-12-05** (a weakening; ledger `notes/specs-only/ledger.md`, coordinator-E #81 7429198297): the
transaction is nested within protobuf-go's recursion limit (`txnModelDepth (txnWireOf b.model) ≤ pbRecursionLimit`),
as `client.client_txn_on`'s `hdp` (the generated client's `kVClient.Txn.spec` premise: the restated `TxnRequest`
model's send carries `marshals`, whose depth part Go's `Marshal` does not check).

**Widened to nested transactions** (F7 S11, 2026-11-26; ledger `notes/specs-only/ledger.md`, review
`notes/axiom-review/f7-txn-nested-review.md`): no `TxnModel.plain b.model` (a read-only transaction is flat anyway,
`txnReadonly_plain`), and the write arm takes `client.txnUpdAtOn`'s condition, `txnNestOk` added: a writing
transaction may nest `OpTxn`s (`examples/lib/authwork`'s T4), as in the in-process `client.client_txn_on`.

**Strengthened before approval** (F7 S5, 2026-11-26, the lead's approval #50 06:35Z; needs a fresh review: done, `f9-auth-combined-review.md`, SOUND): `authFloorD` also says every state member `mid` records from the floor's index `i` on is the history's after a committed prefix `L' ⊒ L₀` (`srvReqLogLb γR L'`), the shape `readCheckedD` has after N1 (`f7-getOn-n1.md`'s R1 argument).

**Narrowed 2026-11-27** (`notes/axiom-review/txnshape-narrowing.md`; a weakening): the write arm requires every
permission of the request to have the shape the permission cache decides, `kvShapeAll (irrTxn tw)` for the wire
transaction, as `client.client_txn_on`'s `hsh`. With auth on, Go refuses a transaction with an empty or inverted
range (the entry commits as a no-op), while the model granted it and `writeAuD`'s update applied its puts.
**2026-11-28, N5 item 1: the shape premise dropped again** (a strengthening; `notes/axiom-review/n5-item1.md`): since
N1b-1 the auth model's verdict is `auth.coversX`, Go's exact one for every range, so the model refuses what Go
refuses and `writeAuD`'s update no longer applies a refused transaction; the in-process `client.client_txn_on`
dropped its `hsh` then.

Proved 2026-12-10 over the client's generic spec (#92 authd stage A); until then an interim trust-boundary axiom (F7, the lead's approval #50 2026-11-26T06:08Z;
`Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/TxnCommitOnDist.lean`). Reviews (`notes/axiom-review/`): first `f7-a.md` (`d946f6cbda`: UNSOUND, the member names a free binder `A`; fixed by `Γ.au`), then `f7-rerev-a.md` (`6d9d9fd662`): SOUND (condition C, the Serve tie). Widened since (S5, S11); reviewed `f7-txn-review.md`, `f7-txn-nested-review.md`, and with the set `f9-auth-combined-review.md` (SOUND). -/
abbrev Txn_CommitOn_dist.spec : Prop :=
  ∀ [NetProtoGS] (cl api txn_ptr : Loc) (eps : List GoString) (V : WEnv GF) (Γ : DistView)
    (cfg : go_etcd_io.etcd.client.v3.Config) (γR : ServerRaftNames)
    (L₀ : List EntryModel) (ctx : GoInterfaceOk) (ctx_desc : context.ContextDesc (IProp GF)) (om : GrpcMd)
    (b : TxnBuild) (Q : KVState → IProp GF),
  Γ.auth = true → γR.raft.log = Γ.kv.rlog → outTokOk (principalOf cfg) om →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      userClientAt cl api eps V Γ cfg ∗ metadata.outMD ctx om ∗ srvReqLogLb γR L₀ ∗
      txnObjAt txn_ptr eps ctx ctx_desc b ∗ txnKvIs txn_ptr api ∗
      ⌜txnModelIn (txnWireOf b.model)⌝ ∗
      ((⌜txn.txnReadonly (txnWireOf b.model) = true ∧ txn.txnServedLocally (txnWireOf b.model) = false⌝ ∗
          □ AU <{ ∃∃ (σ : KVState), etcdKV Γ.kv σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
            <{ etcdKV Γ.kv σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>) ∨
        (⌜txn.txnReadonly (txnWireOf b.model) = false ∧
            (txn.txnPlain (txnWireOf b.model) ∨
              (Γ.kv.lm = .revocable ∧ txnPlainL (txnWireOf b.model))) ∧
            txnNoZeroEnd (txnWireOf b.model) ∧ txnNestOk (txnWireOf b.model)⌝ ∗
          writeAuD Γ.kv (principalOf cfg) (.txn (txnWireOf b.model)) L₀ Q)) ∗
      ⌜txnSizeOk (txnWireOf b.model) ∧ txnModelDepth (txnWireOf b.model) ≤ EtcdPb.pbRecursionLimit⌝ }}
    (App (Val (txn_ptr @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.txn.ty @!! go!"Commit"))
      (Val #()))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ (m : TxnRespM) (σ : KVState), txnRespMsg resp m ∗
        (if txn.txnReadonly (txnWireOf b.model) then iprop(□ Q σ) else Q σ) ∗
        ⌜m.succeeded = (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs (txnWireOf b.model)).1 ∧
          opRespsRel false ((txnWireOf b.model).branch m.succeeded)
            (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs (txnWireOf b.model)).2.2 m.resps ∧
          m.hdr.revision = W64 ((if txn.txnReadonly (txnWireOf b.model) then σ.rev else
            (σ.commit (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs
              (txnWireOf b.model)).2.1).rev : Nat) : Int) ∧
          kvRevFits σ.rev ∧ kvLogOk σ ∧
          (txn.txnReadonly (txnWireOf b.model) = false →
            kvLogOk (σ.commit (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs
              (txnWireOf b.model)).2.1) ∧
          txn.PathsLeaseOk σ.kvs σ.leases.ids
            ((txnWireOf b.model).branch (txn.txnOk σ.kvs (txnWireOf b.model))))⌝ ∗
        (if txn.txnReadonly (txnWireOf b.model) then
          txnReadCheckedD eps Γ γR (principalOf cfg) L₀ (txnWireOf b.model)
        else iprop(∃ tw : txn.TxnModelW, ⌜tw.toModel = txnWireOf b.model⌝ ∗
          writeCheckedD eps Γ γR (principalOf cfg) (irrTxn tw) L₀))) ∨
      ⌜err ≠ GoInterface.nil ∧ resp = null⌝) }}

/-! ### KV read -/

end spec

end authd
end etcd_dist
end EtcdGrove
end Perennial
