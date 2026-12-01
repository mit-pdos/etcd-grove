/- Lean-first (no Rocq counterpart).

`s.saveReady(snap, sn, changed, hs, ents, write, st)` (`examples/raft/kvraft/split.go`, #66): a
`Ready` applied to the storage and its image, holding `M` -- its snapshot `sv` (at `sp`) if `snap`
(`Storage.ApplySnapshot`), its hard state `h` (at `hsp`) if `changed` (`Storage.SetHardState`), its
entries `es` from index `k` (`Storage.Append`) -- and the contents of the file to write for it, in order,
as `ReadyImgs` lists them (none if not `write`; `splitPre`'s -- the snapshot alone, then one image per
entry, with the hard state before the `Ready` -- then the image after the `Ready`, `saveAfter`;
2026-12-01, #66 T3: the sequential driver), each owned as bytes. As
the `Storage` calls' specs, stated over any triples of the `MemoryStorage`'s `ApplySnapshot` (from `R0` to `R1`) and `Append` (from `R1`, or `R0` without a
snapshot, to `R2`) that give back the snapshot and the entries; with the image changes' premises (the
snapshot not refused, the entries within the log plus one, after a snapshot from its index plus one).
The caller holds the replica's `dmu`, and writes the images in the same hold.
-/
module

public import KvRaft.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Defs
public import KvRaft.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.SplitDefs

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
variable [raft_sem : go_etcd_io.raft.v3.Assumptions] [KdStor GF]

/-- See the file header. -/
abbrev Storage.saveReady.spec : Prop :=
  ∀ (s ms : Loc) (γs : MemStorNames) (ip : Loc) (M : StorFile) (hm : HardStateM)
    (snap : Bool) (sp : Loc) (dq : DFrac) (sv : SnapshotM) (ch : Bool) (hsp : Loc) (h : HardStateM)
    (sl : GoSlice) (k : Nat) (es : List EntryM) (write : Bool) (sts : Loc)
    (eood : GoInterface) (R0 R1 R2 : IProp GF),
  (snap = true → ¬ imgSnapStale M sv) →
  (∀ (j : Nat) (e : EntryM), es[j]? = some e → uint.nat e.Index' = k + j) →
  (es ≠ [] → k ≤ uint.nat (snapImg M (if snap then some sv else none)).prev + 1 +
    (snapImg M (if snap then some sv else none)).ents.length) →
  (snap = true → es ≠ [] → k = uint.nat sv.Metadata'.Index' + 1) →
  uint.nat M.prev + 1 + M.ents.length + es.length < 2 ^ 63 →
  (snap = true → uint.nat sv.Metadata'.Index' + 1 + es.length < 2 ^ 63) →
  (snap = true →
    {{ R0 }} (App (Val (ms @!! go.GoType.PointerType MemoryStorage.ty @!! go!"ApplySnapshot")) (Val #sp))
    {{ RET #interface.nil; ownSnapM sp dq sv ∗ R1 }}) →
  {{ (if snap then R1 else R0) ∗ entsRO sl es }}
    (App (Val (ms @!! go.GoType.PointerType MemoryStorage.ty @!! go!"Append")) (Val #sl))
  {{ RET #interface.nil; entsRO sl es ∗ R2 }} →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.raft.kvraft ∗ kdStorRec s ms γs ∗ s.[KStorage, go!"img"] ↦□ ip ∗
      ownImage ip M ∗ memStorMeta ms γs hm ∗ hsOpt hsp h ∗ entsRO sl es ∗ isStats sts ∗
      globalAddr ErrSnapOutOfDate ↦□ eood ∗ R0 }}
    (App (App (App (App (App (App (App (Val (s @!! go.GoType.PointerType kStorageTy @!! go!"saveReady"))
      (Val #snap)) (Val #sp)) (Val #ch)) (Val #hsp)) (Val #sl)) (Val #write)) (Val #sts))
  {{ (imgs : GoSlice), RET #imgs; ∃ (bl : List GoSlice) (Is : List StorFile),
      imgs ↦* bl ∗ ([∗list] b;I ∈ bl;Is, b ↦* encStor I) ∗
      ⌜ReadyImgs M (if snap then some sv else none) ch h k es write Is⌝ ∗
      ownImage ip (saveAfter M (if snap then some sv else none) ch h k es) ∗
      memStorMeta ms γs (if ch then h else hm) ∗ entsRO sl es ∗
      (if snap then ownSnapM sp dq sv ∗ R2 else R2) }}

end spec

end kvraft
end EtcdGrove
end Perennial
