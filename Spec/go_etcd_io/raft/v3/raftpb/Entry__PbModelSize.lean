/-
`(*raftpb.Entry).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`; #37 stage
S3d) on a frozen entry holding exactly `c` (`entRoC`): uncached, it returns `c`'s size (`entrySize`, the
length of `entryEncC c`) and stores the cache (size + 1) atomically, which makes the entry fresh for good
(`entFresh`: the flag of `pbMsg`'s invariant set to the size; 2026-12-03, `notes/decisions.md`, "raft's
`pbMsg` with a size-cache flag"); cached, it returns the cache minus one if the cache is above 0, else
recomputes as uncached, so its result is the size only for a caller holding the witness (`fr`). The size
is claimed only below `2^63` (an `int`; the code sums in wrapping arithmetic): the bound is a premise of
the claim, not of the call, as `PbCodecOk` (which takes none) needs. As `walpb.Record`'s. Lean-first.
-/
module

public import Proof.go_etcd_io.raft.v3.PbEntryEnc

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
abbrev raftpb.Entry.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : EntryC) (cached fr : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ entRoC (GF := GF) l c ∗
      (if fr then entFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType raftpb.Entry.ty @!! go!"PbModelSize")) (Val #cached))
  {{ (n : w64), RET #n; ⌜(cached = false ∨ fr = true) → entrySize c < 2 ^ 63 → sint.Z n = entrySize c⌝ ∗
      (⌜cached = false ∧ entrySize c < 2 ^ 63⌝ -∗ entFresh l c) }}

end spec

end EtcdGrove
end Perennial
