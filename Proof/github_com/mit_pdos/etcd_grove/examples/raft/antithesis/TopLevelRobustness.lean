/- Lean-first (no Rocq counterpart).

# `raft/antithesis`: the top-level robustness result, proved (PENDING under B2)

`raft_antithesis_robust_durable.spec`, stated (a DRAFT for the B2 packet) in
`Spec/github_com/mit_pdos/etcd_grove/examples/raft/antithesis/TopLevelRobustness.lean`, is not proved
yet: B2's program (`driver.go`'s scope constants with restarts and parallel writes on) replaced B1's,
and with it B1's `raft_antithesis_robust_msgs`, in place. Until `RunCluster.specB2` is proved,
`LinkB2Dry.lean`'s `raft_antithesis_robust_durable_of` derives the statement from it; the B2 switch
then proves `raft_antithesis_robust_durable` here, from `antithesis_adequate_of` and the linked
`wp_MainB2`, with no hypothesis.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.LinkB2Dry
