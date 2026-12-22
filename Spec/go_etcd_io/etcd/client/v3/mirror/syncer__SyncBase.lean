/-
`(*mirror.syncer).SyncBase(ctx)` (`client/v3/mirror/syncer.go`). Lean-first (no Rocq counterpart); #102 item 8, 2026-12-22.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.mirror.Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 go_etcd_io.etcd.cache.v3 client mirror

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.mirror.Assumptions]

/-- **`s.SyncBase(ctx)`**, with the caller's persistent read `Q` of etcd's state, its states of one history
(`mirrorReadLaw`): two channels, fed and closed by a goroutine it starts (or by itself, if the read of the current
revision fails). The syncer's revision is from now on `R`, read-only: the one asked, or, for `0`, the current one of a
read (`0` still if that read fails). The responses' channel carries the pages of a copy (`isMirrorPages`), received
with `wp_mirror_receive` from the empty copy (`mirrorRecv γ 0 []`), and is closed after the last; the error channel
carries an error, or is closed without one, and then the whole copy is the prefix's at `R` (`isMirrorErr`,
`mirrorDone_base`). A compacted `R`, a cancelled context or a lost connection is an error. The goroutine blocks when
1024 pages wait: the caller receives until the channel is closed.
The prefix fits a key (`etcdKeyMax`), so that each page's request fits a gRPC message. -/
abbrev syncer.SyncBase.spec : Prop :=
  ∀ (s cl : Loc) (γk : KVNames) (dup : Bool) (p : GoString) (rev : w64) (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (Q : KVState → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.mirror ∗ levelTok 0 ∗ isSyncer (GF := GF) s cl p ∗
      syncerRev s ↦ rev ∗ mirrorClient (GF := GF) cl γk dup ∗ ctxOk ctx cd ∗ ctxErrClient ctx cd ∗ sortNamesOk ∗
      kvReadAu γk Q ∗ mirrorReadLaw Q ∗ ⌜0 ≤ sint.Z rev ∧ p.length ≤ etcdKeyMax⌝ }}
    (App (Val (s @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.mirror.syncer.ty @!! go!"SyncBase"))
      (Val #(GoInterface.ok ctx)))
  {{ (rch ech : Loc), RET (PairV #rch #ech); levelTok 0 ∗ ∃ (γ : MirrorNames) (R : w64), syncerRev s ↦□ R ∗
      ⌜0 ≤ sint.Z R ∧ (rev ≠ W64 0 → R = rev)⌝ ∗
      isMirrorPages (GF := GF) γ rch ∗ mirrorRecv (GF := GF) γ 0 [] ∗
      isMirrorErr γ Q p R ech ∗ spscConsumer γ.err ([] : List GoInterface) }}

end spec

end EtcdGrove
end Perennial
