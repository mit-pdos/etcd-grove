/-
**A member's answer contract at `/members/hashkv`** (#99, helper "http", 2026-12-19; Phase A): the `HkvAns` the
dist deployment's peer protocol carries (`HashKVPeerDefs.lean`), stated at the cluster's history names
(`γ`, `γk`, those of `maintHashAgree`). Untrusted: a definition. Lean-first.

For a request of a revision `rq ≥ 0` (a negative one gets no claim: `hashAnswerAt`'s first arm, A4 of
`notes/defrag-proof/row5-hash-api.md`):
* the hash, compaction and hash revisions are a committed answer (`hashAnswerOk`), so two members' answers at
  one `(HashRevision, CompactRevision)` agree (`hashAnswerOk_agree`: `InitialCheck`'s and `PeriodicCheck`'s
  same-compaction mismatch is unreachable);
* at `rq ≠ 0` the hash revision is `rq` (A2): `InitialCheck` and `CompactHashCheck` ask at a positive revision;
* the header's revision and the compaction revision are below a committed prefix's model (A5; the form
  `hashAnswerOk_peer_bounds` and `PeriodicCheck`'s `peer_bounds_after_read` take): `PeriodicCheck`'s `:227`
  and `:239` alarms.

Its producer (the server's obligation, not built here): `hashKVHandler.ServeHTTP` gets the answer from
`HashStorage().HashByRev`'s sample (`mvcc.api.hashSamplePost`, codex-1's row 5) under an atomic update the
server commits at its KV invariant (`kvApplied`, `hashAnswerOk_of_applied`), for a member whose names are the
history's (`v3rpc.memberOf`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintHashAgree
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.HashKVPeerDefs

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove.CorruptionCheck

open Iris Iris.BI Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **A member's answer at the history names `γ`, `γk`** (see the file header). -/
def hkvMemberAns (γ : ServerRaftNames) (γk : KVNames) : HkvAns GF := fun rq x =>
  iprop(⌜0 ≤ sint.Z rq⌝ →
    hashAnswerOk γ γk x.hrev x.crev x.hash ∗ ⌜rq ≠ W64 0 → x.hrev = rq⌝ ∗
    ∃ A : List EntryModel, srvRLogLb γ A ∗
      ⌜sint.Z x.cur < (kvModel γk A).length ∧ sint.Z x.crev ≤ crevOf γk A⌝)

instance hkvMemberAns_persistent (γ : ServerRaftNames) (γk : KVNames) (rq : w64) (x : HkvAnsM) :
    Persistent (hkvMemberAns (GF := GF) γ γk rq x) := by
  unfold hkvMemberAns; infer_instance

end Perennial.EtcdGrove.CorruptionCheck
