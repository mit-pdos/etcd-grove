/-
Lean-first (no Rocq counterpart).

# The traced deployment's leaves, as the specs see them (#68 H2, 2026-11-30)

The vocabulary of the specs of `examples/antithesis`'s leaf functions (`deployment.go`, `collect.go`,
`server.go`): which deployments the programs run (`hraft_ant.wellFormed`, Go's `WellFormed`, stated in
the kit's vocabulary `hraft_dist.Deployment.WF`), the Go value of a deployment (`hraft_ant.deployRepr`),
the checker's server names and configuration (`serverNames`, `checkCfg`), the timers
(`defaultTiming`, `timingOk`) and what a server's raft configuration is (`raftCfgOk`: the kit's `cfgOk`
but for `PreVoteDisabled`, which is `!preVote`; raft's own proof assumes pre-vote on, `cfgOk`'s
`PreVoteDisabled' = false`).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.TopLevelDefs
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Base
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.tracer.Defs
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.DeployDefs
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.ServerDefs

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial

open Iris Iris.BI

namespace hraft_ant

section pure
variable [GooseExts]

/-- **A deployment the programs run** (Go's `antithesis.WellFormed`): the kit's (`hraft_dist.Deployment.WF`:
1 to 255 servers, 1 to 8 clients, every address valid and distinct), at least three servers
(`MinServers`), and the collector's address valid and none of the kit's. -/
def wellFormed (d : Deployment) : Prop :=
  d.kit.WF ∧ 3 ≤ d.kit.ns ∧ Net.addrOk d.collector = true ∧ d.collector ∉ d.kit.addrs

instance wellFormed_decidable (d : Deployment) : Decidable (wellFormed d) := by
  unfold wellFormed; infer_instance

/-- The checker's names of the servers (`ServerNames`): `tracer.Name` of server `k`'s ID, `k = 1..n`. -/
def serverNames (d : Deployment) : List GoString :=
  (List.range d.kit.ns).map fun (k : Nat) =>
    EtcdGrove.HraftTrace.nameV (github_com.hashicorp.raft.examples.hraftnet.sidOf (W64 ((k + 1 : Nat) : Int)))

/-- The checker's configuration of the deployment (`CheckConfig`): the servers' names, `Nil` `""`, the
run's pre-vote, snapshots on. -/
def checkCfg (d : Deployment) : EtcdGrove.HraftCheck.Config :=
  EtcdGrove.HraftCheck.newConfig (serverNames d) [] d.preVote true

theorem setOf_length_le (xs : List EtcdGrove.HraftCheck.Str) :
    (EtcdGrove.HraftCheck.setOf xs).length ≤ xs.length := by
  have hadd : ∀ (s : EtcdGrove.HraftCheck.SSet) (x : EtcdGrove.HraftCheck.Str),
      (EtcdGrove.HraftCheck.setAdd s x).length ≤ s.length + 1 := by
    intro s x
    unfold EtcdGrove.HraftCheck.setAdd
    simp only
    split
    · omega
    · simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]; omega
  have hfold : ∀ (l : List EtcdGrove.HraftCheck.Str) (s : EtcdGrove.HraftCheck.SSet),
      (l.foldl EtcdGrove.HraftCheck.setAdd s).length ≤ s.length + l.length := by
    intro l
    induction l with
    | nil => intro s; simp
    | cons a t ih =>
      intro s
      simp only [List.foldl_cons, List.length_cons]
      have := ih (EtcdGrove.HraftCheck.setAdd s a); have := hadd s a; omega
  have := hfold xs []
  unfold EtcdGrove.HraftCheck.setOf
  simpa using this

/-- A well-formed deployment's checker configuration is within the checker's bound. -/
theorem checkCfg_bounded (d : Deployment) (h : wellFormed d) :
    EtcdGrove.HraftCheck.Config.Bounded (checkCfg d) := by
  have h1 := setOf_length_le (serverNames d)
  have h2 : (serverNames d).length = d.kit.ns := by simp [serverNames]
  have h3 := h.1.ns_le
  have h4 : hraft_dist.maxServers = 255 := rfl
  unfold EtcdGrove.HraftCheck.Config.Bounded checkCfg EtcdGrove.HraftCheck.newConfig
    EtcdGrove.HraftCheck.numBound
  simp only
  omega

/-- The verified program's timers (`DefaultTiming`): 300 ms heartbeat, 50 ms commit timeout. -/
def defaultTiming : github_com.hashicorp.raft.examples.antithesis.Timing :=
  ⟨W64 300000000, W64 50000000⟩

/-- Timers raft accepts (`ValidateConfig`, and the kit's `cfgOk`): a heartbeat of 5 ms or more, a commit
timeout of 1 ms or more, both below `2^61` ns. -/
def timingOk (tm : github_com.hashicorp.raft.examples.antithesis.Timing) : Prop :=
  5000000 ≤ sint.Z tm.Heartbeat' ∧ sint.Z tm.Heartbeat' < 2 ^ 61 ∧
  1000000 ≤ sint.Z tm.Commit' ∧ sint.Z tm.Commit' < 2 ^ 61

theorem defaultTiming_ok : timingOk defaultTiming := by
  dsimp only [timingOk, defaultTiming]; decide

/-- **Server `i`'s raft configuration** (`raftConfig(id, tm, preVote)`): the kit's `cfgOk` but for
`PreVoteDisabled`, which is `!preVote`; `RestoreCommittedLogs` off; the timers `tm`'s; no snapshot
threshold reached (`NoSnapshotThreshold`, `2^62`), 32 trailing logs. -/
def raftCfgOk (c : github_com.hashicorp.raft.Config) (i : GoString)
    (tm : github_com.hashicorp.raft.examples.antithesis.Timing) (preVote : Bool) : Prop :=
  github_com.hashicorp.raft.cfgOk { c with PreVoteDisabled' := false } i ∧
  c.PreVoteDisabled' = !preVote ∧ c.RestoreCommittedLogs' = false ∧
  c.HeartbeatTimeout' = tm.Heartbeat' ∧ c.ElectionTimeout' = tm.Heartbeat' ∧
  c.LeaderLeaseTimeout' = tm.Heartbeat' ∧ c.CommitTimeout' = tm.Commit' ∧
  c.SnapshotThreshold' = W64 4611686018427387904 ∧ c.TrailingLogs' = W64 32

end pure

section repr
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.Assumptions]

/-- **The Go value `v` holds the deployment `D`** (persistent): its kit (`hraft_dist.deployRepr`), its
collector's address and its pre-vote setting. -/
def deployRepr (v : github_com.hashicorp.raft.examples.antithesis.Deployment) (D : Deployment) : IProp GF :=
  iprop(hraft_dist.deployRepr v.Kit' D.kit ∗ ⌜v.Collector' = D.collector ∧ v.PreVote' = D.preVote⌝)

instance deployRepr_persistent (v : github_com.hashicorp.raft.examples.antithesis.Deployment)
    (D : Deployment) : Persistent (deployRepr (GF := GF) v D) := by
  unfold deployRepr; infer_instance

end repr

end hraft_ant

end Perennial
