/-
`(*walpb.Record).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`; #37 stage
S3) on a frozen record holding exactly `c` (`recRoC`), the size cache in the record's invariant with its
flag (`recHidden`, `recCacheSt`): uncached, it returns `c`'s size (`recSize`, the length of `recEnc c`),
stores the cache (`cacheStore`, size + 1) atomically and sets the flag, leaving the record fresh for good
(`recFresh`); cached, it returns the cache minus one if the cache is above 0, else recomputes as
uncached, so nothing is claimed of its result, unless the caller holds `recFresh` (`fr`): then the cache
holds `cacheStore` of the size and the result is the size. The size is claimed when it fits an `int`
(`recSize c < 2^63`, a premise of the post, not of the call: the call never fails; until #37
S3c-generic, 2026-12-03, a premise of the call, which `proto.SizePb`'s generic proof, taking no bound,
cannot discharge). Until 2026-12-03 (branch `pb37-cacheghost`) the cache was in the mode `Any` and
neither `fr` nor `recFresh` existed (`notes/specs-only/ledger.md`, the entry of that date). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbRecord

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open WalEnc

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

/-- See the file header. -/
abbrev go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : RecC) (cached fr : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ recRoC (GF := GF) l c ∗
      (if fr then recFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty
      @!! go!"PbModelSize")) (Val #cached))
  {{ (n : w64), RET #n; ⌜(cached = false ∨ fr = true) → recSize c < 2 ^ 63 → sint.Z n = recSize c⌝ ∗
      (⌜cached = false ∧ recSize c < 2 ^ 63⌝ -∗ recFresh l c) }}

end spec

end EtcdGrove
end Perennial
