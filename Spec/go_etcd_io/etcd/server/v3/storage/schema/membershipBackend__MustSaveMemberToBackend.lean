/-
`(*membershipBackend).MustSaveMemberToBackend(m)` (`membership.go`): the member backend's save. Until
2026-12-04 a trust boundary (D43 M5b′, 2026-10-26, the user's decision: a contract axiom over the
tracked buckets); since msm-noax proved over its body (`Proof/.../schema/membershipBackend__MustSaveMemberToBackend.lean`).
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRest
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RdPool
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Contracts
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RbUpdS
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.MemberPeer

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section addrs
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- A field of the membership backend `*membershipBackend` `mb`. (I-B; D67 step 3b, ledger 4ca16693ab7/5b4bcc60623) The contract's hook
is lent `d`'s batch-lock read (`rtHeldBL`), which `LockInsideApply` gives it and takes back. -/
abbrev schema.mbF (n : GoString) (mb : Loc) : Loc :=
  structFieldRef go_etcd_io.etcd.server.v3.storage.schema.membershipBackend n mb

end addrs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **`mb.MustSaveMemberToBackend(m)`** (the trust boundary; D43 M5b′, 2026-10-26, the user's
decision): on the membership backend `mb` over the real backend `d`
(`mb.be`, `mb.lg` read-only; `isBackend d.γB …`, persistent, pins the ghost names to that backend,
2026-11-02, round 3: until then a caller could pick names with made-up contents), under the
caller's critical-section contract at the backend's batch lock `P` and post-lock hook `f`
(`isBackend` at `P` and `plHookRO d.γB f`, `f` not `nil`: `P` and `f` are the backend's;
`csContractA`, as the cluster's other writers', `apply.isCluster`), a write session's token
(`apply.bkWT d`, spent: the `Unlock`'s write-back) and the reader's token (`apply.bkRT d`, lent),
it puts the member `m` (owned, read: `json.Marshal`) as `members/<id> := json(m)`
(`memberKey`, `memberEnc` of its value `mm`) into a part of any bucket set `S` containing `members`
(`rbPart d.γB S`, the writer's contents: `bk` to `bkPut bk …`), which comes back **idle**
(`rbOwnIn d.γB S`: `LockInsideApply`, `UnsafePut`, then its `Unlock`, which writes the put back into
the read buffer, the file header's Go basis: a read transaction right after sees it,
`TestBksSaveThenRead`, and every other bucket as the writer has it, `TestBks2WriterAnySIdle`;
2026-11-01, the backend-auth-split stage: until then the whole writer's half `rbOwn`), and returns
`Post`. The `members` bucket exists (`UnsafePut` into a missing bucket is fatal), and is in the backend's
table (`d.P.has mvcc.membersBI`, msm-noax 2026-12-04, the ledger's entry: what `UnsafePut` takes, as
`MustDeleteMemberFromBackend`'s). (R8, 2026-11-07:
restated over mvcc's API, the same meaning: until then over mvcc's store names `γ` with `γ.kb =
some d`, `mvcc.hookOk γ P f` (the store's batch-lock invariant `P`, its frozen non-`nil` hook `f`:
here `isBackend` at `P`, `plHookRO d.γB f`, `f ≠ nil`), `mvcc.csContract` (the same as
`csContractA` at a non-`nil` hook), `mvcc.storeWT γ`/`storeRT γ` (`kbWT`/`kbRT` of `d`, the same
as `apply.bkWT d`/`bkRT d`), and `isBackend` at a separate `Pk`.) (D11 (b) step (ii) slice 4, ledger R-bk `d797074fd69`: at the batch
lock's view-indexed client resource `Pr`, with the caller's one-shot update `rbUpdS Pr S bk bk'` to the part's
end contents, spent under the lock just before the `Unlock`; the callers outside the apply thread at
`Pr := True`, `rbUpdS_true`.) -/
abbrev schema.membershipBackend.MustSaveMemberToBackend.specPlain : Prop :=
  ∀ (mb lg : Loc) (d : mvcc.KBReal) (P : IProp GF) (f : GoFunc)
    (Pre Q Post : IProp GF) (S : GoString → Prop) (bk : GMap GoString backend.BktData) (m : Loc)
    (mm : apply.MemberM) (W : IProp GF) (Pr : GMap GoString backend.BktData → IProp GF),
  S go!"members" → (bk.lookup go!"members").isSome → d.P.has mvcc.membersBI →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      schema.mbF go!"be" mb ↦□
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
          #d.be : GoInterface) ∗
      schema.mbF go!"lg" mb ↦□ lg ∗ ⌜lg ≠ null⌝ ∗
      backend.plHookRO d.γB f ∗ ⌜f ≠ func.nil⌝ ∗ srvApi.csContractA P f Pre Q Post (backend.rtHeldBL d.γB d.P d.be) ∗
      apply.bkWT d ∗ apply.bkRT d ∗
      backend.isBackend d.γB d.P W P d.be Pr ∗
      backend.rbPart d.γB S bk ∗ membership.memberAt m 1 mm ∗
      backend.rbUpdS Pr S bk (apply.bkPut bk go!"members" (apply.memberKey mm.id) (apply.memberEnc mm)) }}
    (App (Val (mb @!! go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.schema.membershipBackend.ty @!!
      go!"MustSaveMemberToBackend")) (Val #m))
  {{ RET #(); Post ∗ apply.bkRT d ∗
      backend.rbOwnIn d.γB S
        (apply.bkPut bk go!"members" (apply.memberKey mm.id) (apply.memberEnc mm)) ∗
      membership.memberAt m 1 mm }}

/-- I-L. Keep Q until the backend write in order to close the installed writer. -/
abbrev schema.membershipBackend.MustSaveMemberToBackend.specCloseFor
    (record : Loc → apply.MemberM → IProp GF) : Prop :=
  ∀ (mb lg : Loc) (d : mvcc.KBReal) (P : IProp GF) (f : GoFunc)
    (Pre Q Post : IProp GF) (S : GoString → Prop) (bk : GMap GoString backend.BktData) (m : Loc)
    (mm : apply.MemberM) (W : IProp GF) (Pr : GMap GoString backend.BktData → IProp GF),
  S go!"members" → (bk.lookup go!"members").isSome → d.P.has mvcc.membersBI →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      schema.mbF go!"be" mb ↦□
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
          #d.be : GoInterface) ∗
      schema.mbF go!"lg" mb ↦□ lg ∗ ⌜lg ≠ null⌝ ∗
      backend.plHookRO d.γB f ∗ ⌜f ≠ func.nil⌝ ∗ Pre ∗ mvcc.api.hookRun P f Pre Q (backend.rtHeldBL d.γB d.P d.be) ∗
      apply.bkWT d ∗ apply.bkRT d ∗
      backend.isBackend d.γB d.P W P d.be Pr ∗
      backend.rbPart d.γB S bk ∗ record m mm ∗
      backend.rbCloseS d.γB P Q Post Pr S bk (apply.bkPut bk go!"members" (apply.memberKey mm.id) (apply.memberEnc mm)) }}
    (App (Val (mb @!! go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.schema.membershipBackend.ty @!!
      go!"MustSaveMemberToBackend")) (Val #m))
  {{ RET #(); Post ∗ apply.bkRT d ∗
      backend.rbOwnIn d.γB S
        (apply.bkPut bk go!"members" (apply.memberKey mm.id) (apply.memberEnc mm)) ∗
      record m mm }}

abbrev schema.membershipBackend.MustSaveMemberToBackend.specClose : Prop :=
  schema.membershipBackend.MustSaveMemberToBackend.specCloseFor
    (fun m mm => membership.memberAt (GF := GF) m 1 mm)

/-- The save retains the peer slice the apply thread will read for UpdatePeer. -/
abbrev schema.membershipBackend.MustSaveMemberToBackend.specClosePeer : Prop :=
  ∀ pu : GoSlice, schema.membershipBackend.MustSaveMemberToBackend.specCloseFor
    (fun m mm => membership.memberAtPeer (GF := GF) m pu 1 mm)

/-- I-L. Both the ordinary caller and the installed entry writer are supported by this lock. -/
abbrev schema.membershipBackend.MustSaveMemberToBackend.spec : Prop :=
  schema.membershipBackend.MustSaveMemberToBackend.specPlain (GF := GF) (hG := hG) ∧
  schema.membershipBackend.MustSaveMemberToBackend.specClose (GF := GF) (hG := hG)

end spec

end EtcdGrove
end Perennial
