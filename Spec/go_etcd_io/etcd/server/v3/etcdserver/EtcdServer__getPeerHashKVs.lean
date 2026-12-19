/-
`(*EtcdServer).getPeerHashKVs(rev)` (`server/etcdserver/corrupt.go:456-503`, fork pin `a495219401b0`): the
corruption checker's `PeerHashByRev` (`hasherAdapter`), asking every other member for its hash at `rev`.
Lean-first (no Rocq counterpart); #99, helper "http", 2026-12-19 (Phase A, spec-first).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.HashByRev

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`s.getPeerHashKVs(rev)`**: a fresh slice of fresh entries, one per peer asked, each a member `pid` other than
`s` of its cluster's URL map `U`, with its URLs, and either `pid`'s answer at `rev` (`resp ≠ nil`: a fresh
response, its `Header` set, `□ Hk pid rev` of its answer) or no response and a non-nil error
(`hkvPeerEntry`). What the checker needs: `InitialCheck` and `PeriodicCheck` dereference `p.resp.Header` of an
entry with `p.resp ≠ nil`, compare its fields with their own hash (`Hk`'s content: `hashAnswerOk`'s agreement
and the peer bounds), call `errors.Is` and `zap.Error` on `p.err` otherwise, and name `p.id` (another member)
in `TriggerCorruptAlarm`.

**The server's fields** it reads (all read-only): its cluster `cl` (`isRaftClusterU cl U`: `Members()`'s
members' peer URLs are `U`'s; its id `cid`), its member id `me`, its logger (`Logger()`, with the reader token
of `lgMu`, given back), its peer round tripper (`peerRtOk`) and the configuration's `ElectionTicks` and `TickMs`
(`Cfg.ReqTimeout()`). **The peers**: every other member's peer URLs serve answers of contract `Hk pid`
(`hkvPeersOk`).

**Go**: `Members()`; the peers (`m.ID ≠ s.MemberID()`, `PeerURLs`); the client `&http.Client{Transport:
s.peerRt, CheckRedirect: … ErrUseLastResponse}`; for each peer with URLs, `HashByRev` at each URL under a fresh
`context.WithTimeout(context.Background(), s.Cfg.ReqTimeout())` until one succeeds (`cancel()` after each),
logging each failure (`zap.Error(lastErr)`); a peer whose every URL failed gets its last error. A peer with no
URL is skipped. -/
abbrev EtcdServer.getPeerHashKVs.spec : Prop :=
  ∀ (s cl lg : Loc) (U : w64 → Option (List GoString)) (cid me et tm : w64) (rt : GoInterface)
    (Hk : w64 → HkvAns GF) (rev : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ context.isClosedchanInit ∗
      srvClusterAddr s ↦□ cl ∗ membership.isRaftClusterU cl U ∗ membership.clusterCid cl cid ∗
      srvMemberIDAddr s ↦□ me ∗
      srvLgAddr s ↦□ lg ∗ zapLoggerOk lg ∗ srvLgReader s ∗
      structFieldRef EtcdServer go!"peerRt" s ↦□ rt ∗ transport.peerRtOk rt ∗
      srvCfgFieldAddr s go!"ElectionTicks" ↦□ et ∗ srvCfgFieldAddr s go!"TickMs" ↦□ tm ∗
      hkvPeersOk U me Hk }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"getPeerHashKVs")) (Val #rev))
  {{ (sl : GoSlice), RET #sl; srvLgReader s ∗
      ∃ ls : List Loc, sl ↦* ls ∗ [∗list] l ∈ ls, hkvPeerEntry U me Hk rev l }}

end spec

end EtcdGrove
end Perennial
