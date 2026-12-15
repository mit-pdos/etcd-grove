/-
`(*EtcdServer).applyConfChange(cc, ep, shouldApplyV3)` (server.go): what a membership change
writes (D43 M5e, 2026-10-26: proved; until then the trust boundary). Lean-first (no Rocq counterpart); see `InvApplier.lean`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.membershipBackend__MustSaveMemberToBackend

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApRes

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.etcd.server.v3.etcdserver
  go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The membership change** (D43 M5e, 2026-10-26: a theorem, proved from the translated body;
until then an axiom, its statement the trust boundary). Two cases, by `v3` (R2d'a, swap batch 1,
2026-11-06: until then the `v3 = false` case was vacuous, its premises `dv ≠ none` and `dv = some n
→ v3 = true`, and the replay had a second spec, `specRep`).

**With `v3`** (`ApplyBoth`), `s.applyConfChange(cc, ep, true)` validates
the change `cc` (`ValidateConfigurationChange`, reading the member backend: its read contract over
the tracked buckets) and applies it to the cluster (`s.cluster`, whose backend is the server's:
the batch lock `E.Pk d` with the post-lock hook `E.f` (strict M1, 2026-11-06: the backend `d` a
`mvcc.KBReal`, named by the tie `E.BkTie`; its write-back and reader tokens `bkWT d`/`bkRT d` in place of
mvcc's `storeWT`/`storeRT`; the hook's triple `hookRun`; R8, 2026-11-07: in place of `mvcc.hookOk`
from the uber applier, the caller's `isBackend` of `d` at `E.Pk d` and the frozen hook
`plHookRO d.γB E.f`, not `nil`, which the restated member backend's contracts take), to raft
(`s.r.ApplyConfChange`: raft's static mode's clause of `srvRaftNode`, or the dynamic contract
`srvRaftNodeDyn`), to `ep.confState` and the backend hooks' conf state (`s.beHooks`,
`isBackendHooks`), and to the transport (`s.r.transport`, `ccMembRes`). Its backend write happens
in one critical section of the batch lock, after the hook (the
caller's hook triple and joint raw-map close on successful validation, a write session's token spent), or, if the validation fails,
there is none and it stores the applying index `(i, t)` into the consistent index (read from
`ciApplying`, which the caller's `Pre` lends; T10 session 10: the caller's wand for it is told the
validation failed, `ccValidOn rs.bk m = false`, the entry's no-lock model fact). It may change `cc` (`NodeId` on a failed
validation), but not its `Id`, and hands it to raft read-only. (2026-10-31, the snapshot track's
S5) `ep.confState` after it is raft's answer, which reports the membership after the change (`epCsIs` of `m'`;
I-N, member-start lead 14, 2026-12-12: until then the voters, `epCsVoters`, false inside the bootstrap batch at a
restart), or, if the validation fails, as before. With the view, the server's facts raft's boot-pending law takes
(`srvCCBoot`), and `m'` a simple membership within the backend hooks' bound.

**Scope** (`ccApplyOkM`): an `AddNode` of a member of raft's configuration whose context
unmarshals to it, not a promotion (the boot entries', `ccAddOk`) or (route B, 2026-11-25) a
promotion (`ccApplyOk`'s second disjunct: with `v3` refused, the premise that it does not validate;
without, `PromoteMember(id, false)`, a log line under the cluster's lock, and no `AddPeer`), and, in raft's dynamic mode
(D43 M5d, the user's decision), a `RemoveNode` of a member of the configuration other than the
local one (`lid`; the stopping server is M6's), so it returns `removed = false`. A replayed `AddNode`'s
node is the local member or one of the transport's peers (`prs`: `AddPeer` of a known peer
returns at once, `AddPeer_known`); (2026-12-12, ledger 4d3ef33b1ec; member-start lead 10) with `v3` a valid change's
node is a known peer or a new one (`AddPeer` of a new id at its boot peer URLs, `AddPeer.spec`: the boot batch's
entries past the backend's index at a restart inside it), and an invalid one calls no `AddPeer`; the members map stays
within its bound.

**Its effect on the rest buckets and the members**: `E.RO` (`srvRestOwnH γB cl H`, the cluster's
`be` field among `H`, `clusterBeOn`) at `rs` goes to `ccRest true m rs` (the member saved and added
or deleted and recorded removed, when the change validates, `ccValidOn rs.bk m`); the
transport's peers to `ccPeersAfter true lid m rs.bk prs`; the cluster's removed map in the dynamic mode
with them (`ccMembRes`), which (2026-12-11, `notes/specs-only/ledger.md`, "`bootClusterRows.spec` …") is at
the members the apply thread holds, `rs.mem` and then `(ccRest true m rs).mem` (its `membersDirOk` kept: a
validated `AddNode` re-adds a present member with its peer URLs, the T4 premise).

**Raft's dynamic mode** (D43 M3): `dv` is the driver's view, `none` in raft's static mode, or
`some γn`; with `v3` it is `some γn`, the node meets the dynamic contract, and the change Go hands
raft (D43 M5d: `ccRaftEff`, the change if it validates, else with `NodeId` `0`; until then both
had to) meets raft's premise (`DynCCPreOp`, the view `(ca, cfg)` to `(k + 1, cs')`).

(2026-11-02, the backend-auth-split stage) It takes the members' buckets as the apply thread writes
them (`membership.membersDecode rs.bk`: its caller's `rs` is an applied log's,
`membersDecode_restModel`), and the current backend's reader pool and the apply thread's token
(`backend.bkRPool`, `threadTok`), which it gives back: for the member backend's reads (the next
stage's pooled readers); and the backend's facts (`srvBeRO d`: its `isBackend`, which the member
backend's read and writes take; 2026-11-02, the backend-auth-split stage).

**Without `v3`, a replayed `AddNode`** (an entry at or below the consistent index, at a restart; at
the pin `673da07c8`, `server.go:2037-2083`): the validation passes without reading
(`membership/cluster.go:306-309`), raft is not called and `ep.confState` is kept
(`server.go:2053-2059`), `beHooks.SetConfState(ep.confState)`, the context unmarshalled and checked
against the node (`ccApplyOkM`: it unmarshals to the node's member), `AddMember(…, false)` only logs
(`membership/cluster.go:402-424`: under the cluster's lock, so it takes the in-memory members, which
`E.RO rs` holds, with their size bound), and `AddPeer` of the node unless it is the local member (a
known peer: `AddPeer_known`). It returns `removed = false`, writes no backend bucket and no member in
memory (`E.RO rs` back, `ccRest false` being the identity), and keeps `ep.confState` and the
transport's peers; it takes none of the `v3` case's resources but those. -/
abbrev EtcdServer.applyConfChange.spec : Prop :=
  ∀ (secured : Bool) (PrW : GMap GoString backend.BktData → IProp GF),
  ∀ (s cc ep : Loc) (m : ConfChangeM) (cs : Loc) (v3 : Bool) (ci : Loc) (ua : GoInterface)
    (E : apply.AEnv GF) (Ch : apply.KChan GF) (γs : ServerRaftNames) (Pre Q Post Adv : IProp GF) (i t : w64)
    (γB : backend.BNames) (cl : Loc) (rs : apply.RestM) (d : mvcc.KBReal) (al st lp : Loc)
    (dv : Option NodeH) (ds : List LogEntry) (v : ConfigView) (k : Nat)
    (m' : Membership) (e : LogEntry)
    (lg bh : Loc) (ix : GoInterfaceOk) (lgh tl : Loc) (lid : w64) (prs : trIds) (lgc : Loc)
    (cid : w64)
    -- (2026-12-12, ledger d8152dcf9a) the applied log and the start index `ccMembRes`'s directory guard is at (kept)
    (k0 : Nat) (A : List EntryModel)
    -- (k0, ledger 2026-12-12, (a′)) the cluster's lock's URL map (`srvObjsOn`'s), any
    {U : w64 → Option (List GoString)},
  ccApplyOkM γs m →
  -- (route B, 2026-11-25) with `v3`, a promotion does not validate on the tracked buckets (its
  -- caller's rest model holds voters only, `ccValidOn_restModel_promote`), so the validated branch
  -- never reaches `PromoteMember(id, true)`
  (v3 = true → membership.ccIsPromote m.context = true → membership.ccValidOn rs.bk m = false) →
  E.RO = srvRestOwnAtH secured E.authMode γB cl (srvObjsOn al st lp cl d.be U) →
  -- (2026-12-12, member-start lead 10) a replayed `AddNode`'s node a peer unless the local member (`AddPeer` of a known
  -- id); with `v3` nothing (an invalid change returns before `AddPeer`, a valid one adds its node, known or new)
  (v3 = false → m.type = W32 0 → m.nodeId ≠ lid → m.nodeId ∈ prs) →
  (m.type = W32 1 → m.nodeId ≠ lid) →
  (m.type = W32 0 →
    GMap.size (GMap.insert m.nodeId (membership.ccMemberAt m) rs.mem) ≤ 2 ^ 62) →
  -- (T4 of `notes/ttlhttp-plan.md`, 2026-12-05) with `v3`, a validated `AddNode` adds a boot member at its boot peer
  -- URLs, which the cluster's lock's URL map `U` gives it (`AddMember`'s premise); (2026-12-12, ledger 4d3ef33b1ec)
  -- until then "re-adds a member already present", false inside the boot batch at a restart
  (v3 = true → m.type = W32 0 → membership.ccValidOn rs.bk m = true →
    ((memBoot γs.raft.boot) !! m.nodeId).map apply.MemberM.peerURLs = some (membership.ccMemberAt m).peerURLs ∧
    U m.nodeId = some (membership.ccMemberAt m).peerURLs) →
  -- (S1b, 2026-11-17) at most `2 ^ 20` voters (`srvMemOk`'s bound): the conf state it hands the
  -- backend hooks fits their bound (`SetConfState`'s `csOkN`)
  GMap.size γs.raft.cfg ≤ 2 ^ 20 →
  -- with `v3` only: the backend, raft's view (2026-10-30, the repair: raft's one mode, a conf
  -- entry's batch hands the view over; until then, without a view, a static cluster) and the
  -- members' buckets
  (v3 = true → E.BkTie = srvBkTie d ∧ d.γB = γB ∧ dv ≠ none ∧
    (∀ n, dv = some n → srvCCPre γs.raft.rule ds v (.v1 (membership.ccRaftEff rs.bk m)) k e m' ∧
      srvCCBoot γs.raft.rule γs.raft.vs ds v k e (membership.ccRaftEff rs.bk m) ∧
      ∃ W : GSet w64, m' = Membership.simple W ∧ GMap.size W ≤ 2 ^ 20) ∧
    (rs.bk.lookup go!"members").isSome ∧ (rs.bk.lookup go!"members_removed").isSome ∧
    d.P.has mvcc.membersBI) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      (if v3 then iprop(
        srvLgAddr s ↦□ lg ∗ zapLoggerOk lg ∗ srvLgReader s ∗
        srvCIAddr s ↦□ ciIface ci ∗ srvUberApplyAddr s ↦ ua ∗ apply.applierFor ua E Ch ∗
        srvRaftNode s γs ∗ srvClusterAddr s ↦□ cl ∗ E.RO rs ∗
        membership.rcLgAddr cl ↦□ lgc ∗ zapLoggerOk lgc ∗ membership.rcCidAddr cl ↦□ cid ∗
        dvCCPre s γs dv v ds ∗
        ownConfChange cc (DFrac.own 1) m ∗ epConfState ep cs ∗
        srvBeHooksAddr s ↦□ bh ∗ storage.isBackendHooks bh ix lgh ∗
        srvTransportAddr s ↦□ srvTrIface tl ∗
        srvMemberIDAddr s ↦□ lid ∗ ccMembRes γs cl tl lid prs k0 A rs.mem ∗ apply.bkRT d ∗
        ⌜membership.membersDecode rs.bk⌝ ∗ backend.bkRPool d.γB d.P d.be ∗ threadTok ∗ srvBeRO d ∗
        apply.bkWT d ∗
        (∃ W : IProp GF, backend.isBackend d.γB d.P W (E.Pk d) d.be PrW) ∗
        backend.plHookRO d.γB E.f ∗ ⌜E.f ≠ func.nil⌝ ∗
        -- (I-R; D67 layer 4b, lead 9) at the batch lock holder's lent read, the one the member save lends
        mvcc.api.hookRun (E.Pk d) E.f Pre Q (backend.rtHeldBL d.γB d.P d.be) ∗
        (⌜membership.ccValidOn rs.bk m = true⌝ -∗ backend.rbCloseS d.γB (E.Pk d) iprop(Q ∗ srvRestPart secured E.authMode d.γB rs.bk) iprop(Post ∗ srvRestPart secured E.authMode d.γB rs.bk) PrW membership.clusterBkts rs.bk
          (apply.bkPut rs.bk go!"members" (apply.memberKey m.nodeId) (apply.memberEnc (membership.ccMemberAt m)))) ∗
        (Pre -∗ ciApplying ci i t ∗ (ciApplying ci i t -∗ Pre)) ∗
        (Pre -∗ ⌜membership.ccValidOn rs.bk m = false⌝ -∗
          WP (App (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!!
          go!"SetConsistentIndex")) (Val #i)) (Val #t)) {{ v, ⌜v = #()⌝ ∗ Adv }}) ∗
        Pre)
      else iprop(
        srvLgAddr s ↦□ lg ∗ zapLoggerOk lg ∗ srvLgReader s ∗
        srvClusterAddr s ↦□ cl ∗ membership.rcLgAddr cl ↦□ lgc ∗ zapLoggerOk lgc ∗
        membership.rcCidAddr cl ↦□ cid ∗
        ownConfChange cc (DFrac.own 1) m ∗ epConfState ep cs ∗
        srvBeHooksAddr s ↦□ bh ∗ storage.isBackendHooks bh ix lgh ∗
        srvTransportAddr s ↦□ srvTrIface tl ∗ srvMemberIDAddr s ↦□ lid ∗
        ccMembRes γs cl tl lid prs k0 A rs.mem ∗ E.RO rs)) }}
    (App (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"applyConfChange"))
      (Val #cc)) (Val #ep)) (Val #v3))
  {{ (removed : Bool) (err : GoInterface), RET (PairV #removed #err);
      ⌜removed = false⌝ ∗ srvLgReader s ∗
      (if v3 then iprop(
        srvUberApplyAddr s ↦ ua ∗
        (∃ (mc : ConfChangeM) (csl : Loc), ownConfChange cc DFrac.discard mc ∗ ⌜mc.id = m.id⌝ ∗
          epConfState ep csl ∗
          (epCsIs csl m' ∨ ⌜membership.ccValidOn rs.bk m = false ∧ csl = cs⌝)) ∗
        E.RO (ccRest true m rs) ∗ (Post ∨ Adv) ∗
        dvCCPost γs dv k m' ∗ ccMembRes γs cl tl lid (ccPeersAfter true lid m rs.bk prs) k0 A (ccRest true m rs).mem ∗
        apply.bkRT d ∗ backend.bkRPool d.γB d.P d.be ∗ threadTok)
      else iprop(
        (∃ m' : ConfChangeM, ownConfChange cc DFrac.discard m' ∗ ⌜m'.id = m.id⌝) ∗
        epConfState ep cs ∗ ccMembRes γs cl tl lid prs k0 A rs.mem ∗ E.RO rs)) }}
end spec

end EtcdGrove
end Perennial
