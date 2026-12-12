/-
`StartCluster(cfg, lg)` (`examples/lib/cluster3/cluster3.go`; until 2026-11-05 the members' and
bridges' part of package `partition`'s `startCluster`, at linkv3p's configuration; W4 of
`notes/watch-cut-plan.md`, 2026-10-22): the three members of configuration `cfg` started and served
(`StartMember`), and a bridge to each member's client address (`StartBridge`). Lean-first (no Rocq
counterpart).

**The triple:** from the package's `isPkgInit`, the right to listen on the configuration's nine
addresses (and to serve the peer addresses with HTTP), the thread token, the cluster's named
premises (`premises`) and the members' WAL directories fresh, `StartCluster(cfg, lg)`, at a logger
`lg` (not null), returns the members, the bridges and `ok`: `false` (a step failed, nothing else
promised), or `true` with the thread token and the cluster up (`clusterUp`: every member at its
bridge with its watch registration, its KV or lease registrations by the lease mode (below), and its
place in the network, every bridge owned and not blackholed, and, in the mode `none`, etcd's KV at
the start store). The clients are the caller's (`NewClient`).

**The pure premises:** the configuration's (`cfgOk`), `bootstrap`'s results (`BootFacts`), and
`StartMember`'s.

**The lease mode** (lease-mono3, 2026-11-06, `notes/lease-mono3-plan.md`, Scope §1, §4 and Q4; hub
step 7's E2): the members' lessors in the mode `lm`, under the lease subsystem's premise at it
(`lease.runCfg lm lm`, `alloc1`'s and `alloc3`'s); (step 2, 2026-11-14, "Step 2 Scope": until then
the scope premise `lm ≠ .revocable`) in the revocable mode the members' ids apart
(`leaseIdsApart`: distinct in their 15 low bits, so that the lease ids the members generate never
collide, `issues/etcd-lease-id-mask-member-prefix.md`; checked per configuration by its Go
`TestMemberIDs`); the lease reads' deployment premise `leasePeersOk` only in a mode that grants
leases. Both premises are gated by the mode, so that no closed theorem at the mode `none` or `mono`
gains a premise. (#90 pg26, S7a) In the revocable mode the caller hands the clock tie's mirror
(`leasetiming.clockTieXc`, at the program's clock instances, which the revocable lessor's timing reads by; the
precondition's last conjunct), vacuous in the other modes. The success is `clusterUp … lm`: in a mode that grants leases every member
registers the lease specs in place of the KV ones; the client's `etcdKV` is returned in every mode (#90, ledger
2026-12-08: a granting cluster's workload puts it in the clients' invariant `kvHalfInv`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.cluster3.StartRes
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.cluster3.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ClockMirror

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace cluster3

open Iris Iris.BI go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.cluster3.Assumptions]

/-- See the file header. -/
abbrev StartCluster.spec : Prop :=
  ∀ (cfg : github_com.mit_pdos.etcd_grove.examples.lib.cluster3.Config)
    (N : Nat) (id₁ id₂ id₃ : w64) (ps : List w64) (ctxs : List (List w8)) (boot : List LogEntry)
    (lg : Loc) (lm : lease.Mode),
  cfgOk cfg → BootFacts id₁ id₂ id₃ ps ctxs boot →
  threadBound GF ≤ 2 ^ 28 →
  -- (per-type stage B3) the levels of a thread token the members' gRPC runs use
  srvLevels (GF := GF) → receiptBound GF ≤ 2 ^ 48 → receiptBound GF ≤ N + 1 →
  -- (2026-11-03, the whole-`bootOk` review, A) the write budget `bootstrap`'s own write-backs leave
  N + 7 + bootWB ≤ backend.wbInit →
  apply.backendUnderQuota → grpcRepliesFit →
  storage.diskOk →
  -- (#85) the run's `httpmuxgo121` GODEBUG setting not `"1"` (`http.mux_handlerOk_spec`'s hypothesis)
  net.http.godebugHttpmuxgo121 ≠ go!"1" → v3rpc.ServerMethodSets →
  -- (lease-mono3) the lease mode: the subsystem's premise at it, (step 2) in the revocable mode the
  -- members' ids apart (see the file header), and the lease reads' deployment premise in a mode
  -- that grants leases
  lease.runCfg (GF := GF) lm lm → (lm = .revocable → leaseIdsApart [id₁, id₂, id₃]) →
    (lm ≠ .none → leasePeersOk) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.cluster3 ∗
      -- (sweep repairs 1, R1-2) the logger a zap logger (until then `lg ≠ null`)
      zapLoggerOk lg ∗
      -- (2026-11-05, hub step 7's E2, D1) the cluster's start bundle: each member's (its WAL
      -- directory fresh, its peer and client addresses free, the peer's HTTP protocol unregistered)
      -- and the bridges' addresses free
      startRes (GF := GF) cfg ∗
      threadTok ∗ premises cfg N id₁ id₂ id₃ ps ctxs boot ∗
      -- (#90 pg26, S7a) in the revocable mode the clock tie's mirror at some clock name (the KV invariant's lease
      -- timing carries it, `leaseTimeInvK`); vacuous in the other modes (`leasetiming.clockTieXcE_nonRev`)
      (∃ clk : GName, ⌜lm = .revocable⌝ -∗ leasetiming.clockTieXc clk) }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.cluster3.StartCluster))
      (Val #cfg)) (Val #lg))
  {{ (srvs brs : GoSlice) (ok : Bool), RET (PairV (PairV #srvs #brs) #ok);
      ⌜ok = false⌝ ∨
      (⌜ok = true⌝ ∗ threadTok ∗ clusterUp cfg id₁ id₂ id₃ (LogEntry.toEntries boot 0) srvs brs lm) }}

end spec

end cluster3
end EtcdGrove
end Perennial
