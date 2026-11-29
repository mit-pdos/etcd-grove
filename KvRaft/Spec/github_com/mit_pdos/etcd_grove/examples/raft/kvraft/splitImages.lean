/- Lean-first (no Rocq counterpart).

`splitImages(before, after, snap, ents, changed, st)` (`examples/raft/kvraft/split.go`, #66): the writes 1
to 3 of a split `Ready` (`splitPre`), each the encoding of an image with the hard state before the
`Ready` (`M.hs`), on the image `before` holding `M` and `after` holding `A`, the snapshot `so` (at `sp`,
`nil` if none), the entries `es` (from index `k`), for some cut points `cs` (`ChunkCuts`, chosen at
random). Each byte slice returned is owned. The premises are the image changes': the snapshot not
refused by `M`, the entries consecutive from `k`, within `M`'s log plus one, and after a snapshot from
its index plus one. The images are only read.
-/
module

public import KvRaft.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.SplitDefs
public import KvRaft.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.TransportDefs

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
abbrev splitImages.spec : Prop :=
  ∀ (bp ap : Loc) (M A : StorFile) (sp : Loc) (dq : DFrac) (so : Option SnapshotM)
    (sl : GoSlice) (k : Nat) (es : List EntryM) (ch : Bool) (sts : Loc) (eood : GoInterface),
  (∀ sv, so = some sv → ¬ imgSnapStale M sv) →
  (∀ (j : Nat) (e : EntryM), es[j]? = some e → uint.nat e.Index' = k + j) →
  (so = none → es ≠ [] → k ≤ uint.nat M.prev + 1 + M.ents.length) →
  (∀ sv, so = some sv → es ≠ [] → k = uint.nat sv.Metadata'.Index' + 1) →
  uint.nat M.prev + 1 + M.ents.length + es.length < 2 ^ 63 →
  (∀ sv, so = some sv → uint.nat sv.Metadata'.Index' + 1 + es.length < 2 ^ 63) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.raft.kvraft ∗ ownImage bp M ∗ ownImage ap A ∗
      snapOpt sp dq so ∗ entsRO sl es ∗ isStats sts ∗ globalAddr ErrSnapOutOfDate ↦□ eood }}
    (App (App (App (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.raft.kvraft.splitImages)) (Val #bp)) (Val #ap)) (Val #sp)) (Val #sl))
      (Val #ch)) (Val #sts))
  {{ (imgs : GoSlice), RET #imgs; ∃ (bl : List GoSlice) (cs : List Nat),
      imgs ↦* bl ∗ ownSliceCap GoSlice imgs (DFrac.own 1) ∗
      ([∗list] b;I ∈ bl;splitPre M so ch A k es cs, b ↦* encStor I) ∗
      ⌜ChunkCuts es.length cs⌝ ∗
      ownImage bp M ∗ ownImage ap A ∗ snapOpt sp dq so ∗ entsRO sl es }}

end spec

end kvraft
end EtcdGrove
end Perennial
