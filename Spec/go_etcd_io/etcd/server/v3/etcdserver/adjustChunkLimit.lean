/-
`adjustChunkLimit(lastLimit, lastSize, targetSize)` (`v3_server.go`): the next page's limit of a
streamed range. Lean-first (no Rocq counterpart); #101 item 7, stage 1 (2026-12-21).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BaseApply

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`adjustChunkLimit(lastLimit, lastSize, targetSize)`**, any arguments: a limit other than `0`
(`0` would mean "no limit" to `txn.Range`), and, from a positive `lastLimit` below `2 ^ 62` (no
overflow of its doubling), a positive one at most twice it (doubled, halved or kept, then `0` made
`1`). (I-R: what `rangeStream`'s page loop needs of its next page's limit.) -/
abbrev adjustChunkLimit.spec : Prop :=
  ∀ (lastLimit lastSize targetSize : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver }}
    (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.adjustChunkLimit)) (Val #lastLimit))
      (Val #lastSize)) (Val #targetSize))
  {{ (n : w64), RET #n; ⌜n ≠ W64 0 ∧ (1 ≤ sint.Z lastLimit → sint.Z lastLimit < 2 ^ 62 →
      1 ≤ sint.Z n ∧ sint.Z n ≤ 2 * sint.Z lastLimit)⌝ }}

end spec

end EtcdGrove
end Perennial
