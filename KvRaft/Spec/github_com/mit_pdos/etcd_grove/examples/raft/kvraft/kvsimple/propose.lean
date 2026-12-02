/-
`propose(d, op)` (kvsimple.go): the operation `pl`, minted at the store (its datum `pl ↪[γ.r.ops]□ γp`,
its slot's predicate `Ψ` and the slot's token), proposed at random replicas until one answers; it
returns what the slot's atomic update gave (`kd_collect`), as kvcheck's `do` after its minting.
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
abbrev propose.spec : Prop :=
  ∀ (γ : KdNames) (cf : List w8 → Prop) (d : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.Deployment)
    (ls : List GoString) (op : GoSlice) (pl : List w8) (γp : GName × GName) (Ψ : List w8 → IProp GF),
  (pl.length : Int) + 17 < 2 ^ 63 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple ∗
      isClient (kvFacts γ cf) d.Replicas' ls ∗ rkvInv γ ∗ op ↦*□ pl ∗
      pl ↪[γ.r.ops]□ γp ∗ savedPredOwn γp.1 DFrac.discard Ψ ∗ token γp.2 }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.propose)) (Val #d)) (Val #op))
  {{ (v : GoString), RET #v; Ψ v }}

end spec

end raft_kvsimple
end EtcdGrove
end Perennial
