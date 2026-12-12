/-
`(*raftpb.ConfState).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`; #37 stage
S3d) on a `*ConfState` at `dq` holding exactly `c` (`csPtsCC`), its size cache in its `protobuf` invariant
(`pbMsg`, with the size cache's flag, whose carrier is the conf state's frozen fields, `PbLevelCells.lean`):
uncached, it returns `c`'s size (`csSize`, the length of its encoding `csEncC`: each list element a tag and
a varint, `AutoLeave` a tag and a varint, the unknown fields) and stores the cache (size + 1, or 0 past
`MaxInt32 - 1`) atomically, which makes a frozen conf state (`dq = □`) fresh for good (`csFresh`); cached,
it returns the cache minus one if the cache is above 0, else recomputes as uncached, so its result is the
size only for a caller holding the witness (`fr`). The size is claimed only below `2^63` (the code sums in
wrapping `int` arithmetic). The message is given back. As `ConfChangeSingle`'s (until 2026-12-03 the cache
mode `Any`, no witness: ledger 2026-12-03). Lean-first.
-/
module

public import Proof.go_etcd_io.raft.v3.PbEncLoop
public import Proof.go_etcd_io.raft.v3.PbSnapEnc
public import Proof.go_etcd_io.raft.v3.PbCsOwn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- See the file header. -/
abbrev raftpb.ConfState.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (dq : DFrac) (c : CSC) (al : Bool) (cached fr : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ csPtsCC (GF := GF) l dq c al ∗
      (if fr then csFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType raftpb.ConfState.ty @!! go!"PbModelSize")) (Val #cached))
  {{ (n : w64), RET #n; csPtsCC l dq c al ∗
      ⌜(cached = false ∨ fr = true) → csSize c < 2 ^ 63 → sint.Z n = csSize c⌝ ∗
      (⌜cached = false ∧ dq = DFrac.discard ∧ csSize c < 2 ^ 63⌝ -∗ csFresh l c) }}

/-- **On an owned conf state** (`csOwnP`: owned whole, its size cache `sc` held by the caller; 2026-12-12,
pbfrac): uncached, or cached with the cache already `cacheStore` of the size, the size, and the cache then
`cacheStore` of it (claimed below `2^63`). For an owned message holding the conf state (walpb's `Snapshot`,
`pbSnapO`), whose cached append reads this cache. -/
abbrev raftpb.ConfState.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : CSC) (sc : w32) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ csOwnP (GF := GF) l c sc ∗
      ⌜cached = true → sc = cacheStore (csSize c)⌝ }}
    (App (Val (l @!! go.GoType.PointerType raftpb.ConfState.ty @!! go!"PbModelSize")) (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, csOwnP l c sc' ∗
      ⌜csSize c < 2 ^ 63 → sint.Z n = csSize c ∧ sc' = cacheStore (csSize c)⌝ }}

end spec

end EtcdGrove
end Perennial
