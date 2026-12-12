/-
`(*membershipBackend).MustReadMembersFromBackend()` (`membership.go`): the member backend's read, proved from its
body since mrm-noax (2026-12-05); from D43 M5b′ (2026-10-26, the user's decision) until then a trust-boundary
axiom over the tracked buckets. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.membershipBackend__MustSaveMemberToBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.IdleRead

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
variable [mem_sem : go_etcd_io.etcd.server.v3.etcdserver.api.membership.Assumptions]

/-- **`mb.MustReadMembersFromBackend()`** (proved since mrm-noax, 2026-12-05; until then the trust boundary; D43 M5b′, 2026-10-26, the user's
decision; restated 2026-11-01, the backend-auth-split stage): on the membership backend `mb` over
the real backend `d`, with a pooled reader's resource and the caller's
thread token (`backend.bkRPool`, `threadTok`: one read transaction, its slot borrowed and given back)
and **the idle part of the membership buckets** at `bk` (`rbOwnIn d.γB membership.memberBkts bk`),
which are as the apply thread writes them (`membership.membersDecode bk`: members' keys to members'
encodings, removed members' keys), it returns the members' map and the removed map they decode to
(`membersOfBk bk`: the members' records with their peer URLs and, route B 2026-11-25, their
`IsLearner` flags, `membersRead`, and the removed ids). Go (at the etcd pin `6b942d23f`:
`schema/membership.go:84-117`): `readMembersFromBackend` reads both buckets through
`be.ReadTx()` (`RLock`, two `UnsafeForEach`, `RUnlock`), which sees the idle part's contents (the
file header's Go basis: no write to them since the holder's last `Unlock`); every key parses
(`snapshotmeta.MustParseMemberID` for a member, `mustParseMemberIDFromBytes` for a removed one, of `BackendMemberKey`'s hex) and every value unmarshals to a non-nil
member (`json.Marshal` of a `*Member` is a JSON object), so no `lg.Panic` and a record per key.
Each record is fresh (`schema/snapshotmeta/read.go:54-70`, `ReadMembers`, which
`readMembersFromBackend` calls through `UnsafeReadMembers`: `m := &membership.Member{ID: memberID}`,
then `json.Unmarshal(v, &m)`, which decodes into `*m`), so the caller owns its fields, `RaftAttributes.PeerURLs` (a fresh slice)
and `RaftAttributes.IsLearner` among them; which values they hold is `membersOf`'s
(`membersOf_decode`). (Bootstrap restart S1, 2026-11-29; `ID` too, `memberReadAt`'s `mIDAddr l ↦ k`:)
**each record's `ID` is its map key**: the map is keyed by the parsed key (`members[memberID] = m`), the
`ID` preset to it, and `json.Unmarshal` overwrites it with the value's `"id"` (tag `json:"id"`, no
`omitempty`, no JSON methods), which `membersDecode` makes `mm.id` for the key `memberKey mm.id`. Without
the premise a value `{"id":2}` under the key `1` gives key 1 with ID 2 (`TestReviewMRMMismatch`); the fresh
review (2026-11-29, #34, SOUND) read back 8 saved members with `ID` the key (`TestReviewMRMIDField`).
(Until 2026-11-01 the pre took the writer's half `rbOwn d.γB bk`, the store's reader token and no
decoding premise, which made it false: a caller inside a batch with a pending delete of a member
reads the old member, `TestBksReadInsidePendingBatch`; an undecodable key panics,
`TestBksReadUndecodableMember`; a `null` value gives a nil member, `TestReview5NullMemberValue`;
all in `examples/axiomcx/backend-auth-split/`.) (B3, 2026-12-04, coordinator-E #50 7419009237: **whole
records** over the proved decoder's model, `membersReadT`: every value decodes without error
(`memDecodeT` from `Member{ID: id}`: `json.Marshal` of a `*Member` unmarshals back), and each record
holds what decoding leaves, `memDecPostT`, every field with its URL slices' nil-ness, its `ID` the
key; until then `membersRead` of `(membersOfBk bk).1`, its consequence `membersReadT_read`.) (recover-proof item 2,
2026-12-04, ledger, coordinator-E #50 7424510827: `memDecPostT` also says the peer URLs are non-nil when the decoder says so,
an array, `[]` included, decoding to a fresh slice, as Go's `encoding/json` does: `TestMemberSaveReadT`'s
`sameRecord` compares the nil-ness both ways; a fresh review of it is the addendum to `notes/axiom-review/member-readt-b3.md`.) (mrm-noax, 2026-12-05, ledger, coordinator-E #50 7433436655: proved from
the body, over `readTx.UnsafeForEach`, `snapshotmeta.ReadMembers` and the encoding/json model's `**Member` decode;
the pre gained the two buckets' table entries `d.P.has mvcc.membersBI`, `d.P.has mvcc.membersRemovedBI` and the
persistent `backend.rbNoClaim d.γB d.P membership.memberBkts`: the read sees `bk` by the idle-read law, which needs
the buckets unclaimed, `backend.rtHeld_rbOwnIn_idleNC`.) -/
abbrev schema.membershipBackend.MustReadMembersFromBackend.spec : Prop :=
  ∀ (mb lg : Loc) (d : mvcc.KBReal) (W Pk : IProp GF) (Pr : GMap GoString backend.BktData → IProp GF) (bk : GMap GoString backend.BktData),
  membership.membersDecode bk → d.P.has mvcc.membersBI → d.P.has mvcc.membersRemovedBI →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      schema.mbF go!"be" mb ↦□
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
          #d.be : GoInterface) ∗
      schema.mbF go!"lg" mb ↦□ lg ∗ ⌜lg ≠ null⌝ ∗ backend.isBackend d.γB d.P W Pk d.be Pr ∗
      backend.bkRPool d.γB d.P d.be ∗ threadTok ∗ backend.rbNoClaim d.γB d.P membership.memberBkts ∗
      backend.rbOwnIn d.γB membership.memberBkts bk }}
    (App (Val (mb @!! go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.schema.membershipBackend.ty @!!
      go!"MustReadMembersFromBackend")) (Val #()))
  {{ (mp rp : Loc), RET (PairV #mp #rp); backend.bkRPool d.γB d.P d.be ∗ threadTok ∗
      backend.rbOwnIn d.γB membership.memberBkts bk ∗
      membership.membersReadT mp bk ∗
      rp ↦$ (membership.membersOfBk bk).2 }}


end spec

end EtcdGrove
end Perennial
