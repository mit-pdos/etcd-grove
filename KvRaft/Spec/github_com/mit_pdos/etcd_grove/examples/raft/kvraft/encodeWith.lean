/- Lean-first (no Rocq counterpart).

`encodeWith(m, hs)` (`examples/raft/kvraft/split.go`, #64): `encode` (`Storage.encode.spec`) of the
image `m` holding `M`, with the hard state `hs` in place of its own: the bytes of `M` with `hs` as its
hard state (`encStor (imgSetHardState M hs)`). (2026-11-29, #66: of an image, not of a storage's: a
split `Ready`'s images are copies.)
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
  ∀ (ip hsp : Loc) (M : StorFile) (hs : HardStateM),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.raft.kvraft ∗
      ownImage ip M ∗ hsOpt hsp hs }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.raft.kvraft.encodeWith)) (Val #ip))
      (Val #hsp))
  {{ (sl : GoSlice), RET #sl; sl ↦* encStor (imgSetHardState M hs) ∗ ownSliceCap w8 sl (DFrac.own 1) ∗
      ownImage ip M }}

end spec

end kvraft
end EtcdGrove
end Perennial
