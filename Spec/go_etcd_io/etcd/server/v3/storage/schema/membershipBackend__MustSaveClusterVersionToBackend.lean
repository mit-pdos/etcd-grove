/-
`(*membershipBackend).MustSaveClusterVersionToBackend(ver)` (`membership.go:145-152`): the cluster
version's save, `cluster/clusterVersion := ver.String()` in one write session. Until 2026-12-08 names
only (`RaftCluster.SetVersion`'s row of `apply.isClusterRest` trusted); since cluster-writers proved over
its body (`Proof/.../schema/membershipBackend__MustSaveClusterVersionToBackend.lean`). Lean-first (no Rocq
counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RbUpdS
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.membershipBackend__MustSaveMemberToBackend

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **`mb.MustSaveClusterVersionToBackend(ver)`** (cluster-writers, 2026-12-08), as
`MustSaveMemberToBackend`'s spec: on the membership backend `mb` over the real backend `d` (`mb.be`
read-only, `isBackend d.γB …` at the caller's batch lock `P`, the hook `f` not `nil`), under the caller's
critical-section contract (`csContractA`: `LockInsideApply` runs the hook, `Unlock` the close), a write
session's token (spent) and the reader's token (lent), it puts the version `ver` (read: `ver.String()`,
`semver.render x`) as `cluster/clusterVersion := render x` (`apply.clusterVersionKey`) into a part of any
bucket set `S` containing `cluster` (`rbPart d.γB S bk`, the writer's contents), which comes back idle
(`rbOwnIn`: `Unlock` writes the put back into the read buffer), and returns `Post`. The `cluster` bucket
exists (`UnsafePut` into a missing bucket is fatal) and is in the backend's table (`d.P.has
mvcc.clusterBI`). (The close does not see
the put: v2 §3's `csContractW` is not on `lean`; the spec states what `MustSaveMemberToBackend`'s does.) (D11 (b) step (ii) slice 4, ledger R-bk `d797074fd69`, confirmed by E `bb4a76ab190`: at the batch
lock's view-indexed client resource `Pr`, with the caller's one-shot update `rbUpdS Pr S bk bk'` to the part's
end contents, spent under the lock just before the `Unlock`; callers at `Pr := True` take `rbUpdS_true`.) (I-B; D67 step 3b, ledger 4ca16693ab7/5b4bcc60623) The contract's hook
is lent `d`'s batch-lock read (`rtHeldBL`), which `LockInsideApply` gives it and takes back. -/
abbrev schema.membershipBackend.MustSaveClusterVersionToBackend.specPlain : Prop :=
  ∀ (mb : Loc) (d : mvcc.KBReal) (P : IProp GF) (f : GoFunc)
    (Pre Q Post : IProp GF) (S : GoString → Prop) (bk : GMap GoString backend.BktData) (ver : Loc)
    (dq : DFrac) (x : github_com.Masterminds.semver.v3.Version) (W : IProp GF) (Pr : GMap GoString backend.BktData → IProp GF),
  S go!"cluster" → (bk.lookup go!"cluster").isSome → d.P.has mvcc.clusterBI →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      schema.mbF go!"be" mb ↦□
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
          #d.be : GoInterface) ∗
      backend.plHookRO d.γB f ∗ ⌜f ≠ func.nil⌝ ∗ srvApi.csContractA P f Pre Q Post (backend.rtHeldBL d.γB d.P d.be) ∗
      apply.bkWT d ∗ apply.bkRT d ∗
      backend.isBackend d.γB d.P W P d.be Pr ∗
      backend.rbPart d.γB S bk ∗ ver ↦{dq} x ∗
      backend.rbUpdS Pr S bk (apply.bkPut bk go!"cluster" apply.clusterVersionKey (semver.render x)) }}
    (App (Val (mb @!! go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.schema.membershipBackend.ty @!!
      go!"MustSaveClusterVersionToBackend")) (Val #ver))
  {{ RET #(); Post ∗ apply.bkRT d ∗
      backend.rbOwnIn d.γB S (apply.bkPut bk go!"cluster" apply.clusterVersionKey (semver.render x)) ∗
      ver ↦{dq} x }}

/-- I-L. (D67 lead 24) **The installed writer's form** (as `MustSaveMemberToBackend.specClose`): the hook's `Pre`
and run, and ONE `backend.rbCloseS` at the backend contract's `Pr` in place of the contract's close, spent under the
lock after the put, before the `Unlock` (`writerCluster_pre`'s close, threaded through `apply.isCluster`). -/
abbrev schema.membershipBackend.MustSaveClusterVersionToBackend.specClose : Prop :=
  ∀ (mb : Loc) (d : mvcc.KBReal) (P : IProp GF) (f : GoFunc)
    (Pre Q Post : IProp GF) (S : GoString → Prop) (bk : GMap GoString backend.BktData) (ver : Loc)
    (dq : DFrac) (x : github_com.Masterminds.semver.v3.Version) (W : IProp GF) (Pr : GMap GoString backend.BktData → IProp GF),
  S go!"cluster" → (bk.lookup go!"cluster").isSome → d.P.has mvcc.clusterBI →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      schema.mbF go!"be" mb ↦□
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
          #d.be : GoInterface) ∗
      backend.plHookRO d.γB f ∗ ⌜f ≠ func.nil⌝ ∗ Pre ∗ mvcc.api.hookRun P f Pre Q (backend.rtHeldBL d.γB d.P d.be) ∗
      apply.bkWT d ∗ apply.bkRT d ∗
      backend.isBackend d.γB d.P W P d.be Pr ∗
      backend.rbPart d.γB S bk ∗ ver ↦{dq} x ∗
      backend.rbCloseS d.γB P Q Post Pr S bk (apply.bkPut bk go!"cluster" apply.clusterVersionKey (semver.render x)) }}
    (App (Val (mb @!! go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.schema.membershipBackend.ty @!!
      go!"MustSaveClusterVersionToBackend")) (Val #ver))
  {{ RET #(); Post ∗ apply.bkRT d ∗
      backend.rbOwnIn d.γB S (apply.bkPut bk go!"cluster" apply.clusterVersionKey (semver.render x)) ∗
      ver ↦{dq} x }}

/-- I-L. Both the ordinary caller and the installed entry writer. -/
abbrev schema.membershipBackend.MustSaveClusterVersionToBackend.spec : Prop :=
  schema.membershipBackend.MustSaveClusterVersionToBackend.specPlain (GF := GF) (hG := hG) ∧
  schema.membershipBackend.MustSaveClusterVersionToBackend.specClose (GF := GF) (hG := hG)

end spec

end EtcdGrove
end Perennial
