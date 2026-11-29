/- Lean-first (no Rocq counterpart).

`encodeWith(s, hs)` (`examples/raft/kvraft/nodecontract.go`, #64): `s.encode()` (`Storage.encode.spec`)
with the hard state `hs` in place of the image's: the bytes of the image `M` with `hs` as its hard state
(`encStor (imgSetHardState M hs)`). The caller holds the replica's `dmu`, which holds the image.
-/
module

public import KvRaft.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Image

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace kvraft

open Iris Iris.BI go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

/-- See the file header. -/
abbrev encodeWith.spec : Prop :=
  ∀ (s ip hsp : Loc) (M : StorFile) (hs : HardStateM),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.raft.kvraft ∗
      s.[KStorage, go!"img"] ↦□ ip ∗ ownImage ip M ∗ hsOpt hsp hs }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.raft.kvraft.encodeWith)) (Val #s))
      (Val #hsp))
  {{ (sl : GoSlice), RET #sl; sl ↦* encStor (imgSetHardState M hs) ∗ ownSliceCap w8 sl (DFrac.own 1) ∗
      ownImage ip M }}

end spec

end kvraft
end EtcdGrove
end Perennial
