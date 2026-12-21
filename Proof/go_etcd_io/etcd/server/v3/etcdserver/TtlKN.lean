/-
**A lease's TTL, self-contained** (the keep-alive TTL step, 2026-12-21; `/shared/tmp/ps2/keepalive/ttl-design.md`
A): `ttlKN`, the cluster's TTL of a lease as a renewal's and a grant's answers carry it to a client, who compares them
(`ttlKN_agree`, `LeaseCloseLemmas.lean`). Defs tier; its own module so that what states it (the renewal path's specs,
the client's) need not rebuild with the request path's vocabulary. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The TTL of lease `id` is `t`, self-contained** (persistent): `ttlK` (at a committed prefix `P` the lease is
live with the requested TTL `tr`, clamped by the cluster's `grantTTL`) with what the agreement of two of them needs
carried along, so that they agree without the KV invariant (`ttlKN_agree`): the prefix's grant ids distinct, the
start log lease-free and the deployment revocable. -/
def ttlKN (γk : KVNames) (id t : w64) : IProp GF :=
  iprop(∃ (P : List EntryModel) (tr : w64), monoListLbOwn γk.rlog P ∗
    ⌜(id, tr) ∈ kvLeases γk P ∧ (logRevGrantIds γk.lm P).Nodup ∧ mvcc.LogNoLease γk.log0 ∧
      γk.lm = .revocable ∧ t = lease.grantTTL γk.lt.mt tr⌝)

instance ttlKN_persistent (γk : KVNames) (id t : w64) : Persistent (ttlKN (GF := GF) γk id t) := by
  unfold ttlKN; infer_instance

/-- **The server's renewal TTL fact** (persistent): in a revocable deployment, `ttlKN`. What a renewal's answer
carries in the server's specs (`EtcdServer.leaseRenewAsPrimary.spec`, `EtcdServer.LeaseRenew.spec`). -/
abbrev ttlKNr (γk : KVNames) (id t : w64) : IProp GF :=
  iprop(⌜γk.lm = .revocable⌝ -∗ ttlKN γk id t)

end defs

end EtcdGrove
end Perennial
