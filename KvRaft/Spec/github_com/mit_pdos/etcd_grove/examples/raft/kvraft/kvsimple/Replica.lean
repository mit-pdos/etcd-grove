/-
`Replica(d, i)` (kvsimple.go): replica `i + 1`'s process: `WellFormed(d)` and `i < len(d.Replicas)`
(else it returns at once), then kvraft's `RunNode` at the deployment's addresses joined by commas
(`JoinAddrs`), its directory and `simpleOpts`; `RunNode.spec`'s resources at those, at the address
list `ls` itself (`splitAddrs (joinAddrs ls) = ls`), needed only if the check passes. Like
`RunNode.spec`, it is stated at the protocols' facts `F` and the start resource `S`.
-/
module

public import KvRaft.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace raft_kvsimple

open Iris Iris.BI Net kvraft go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [NetProtoGS]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.Assumptions]
variable [go.IntoValInj GoString]
variable [kvraft_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions] [KdStor GF]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

attribute [local instance] kdStorageModel

/-- See the file header. -/
abbrev Replica.spec (F : KvFacts GF)
    (S : w64 → GoString → github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Options → GMap w64 GoString → IProp GF) :
    Prop :=
  ∀ (d : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.Deployment) (ls : List GoString)
    (i : w64) (eof ed : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple ∗
      d.Replicas' ↦*□ ls ∗
      (⌜wellFormed ls d.Voters' d.Dir' = true ∧ uint.nat i < ls.length⌝ -∗
        (∀ a, ⌜ls[uint.nat i]? = some a⌝ -∗
          addrProto a (kvP F (i + W64 1)) (kvQ F (i + W64 1))) ∗
        (∀ M, ⌜addrMapOk ls M⌝ -∗ S (i + W64 1) d.Dir' (simpleOpts d.Voters') M)) ∗
      globalAddr io.EOF ↦□ eof ∗ globalAddr internal.poll.ErrDeadlineExceeded ↦□ ed ∗
      context.isClosedchanInit }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.Replica)) (Val #d)) (Val #i))
  {{ RET #(); True }}

end spec

end raft_kvsimple
end EtcdGrove
end Perennial
