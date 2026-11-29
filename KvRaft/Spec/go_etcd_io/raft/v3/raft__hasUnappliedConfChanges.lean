-- The copy for the part `KvRaft/` of `RaftNoAx/Spec/go_etcd_io/raft/v3/raft__hasUnappliedConfChanges.lean` (etc/copy-part.py; rerun it, do not edit).
/-
Port of `election_proof/spec_raft__hasUnappliedConfChanges.v` (feb5c73d4).

Lean notes: `None` is `none`.
-/
module

public import KvRaft.Proof.go_etcd_io.raft.v3.InvRaftPhys

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- `r.hasUnappliedConfChanges()`: whether a committed entry not applied yet (at
`(applied, committed]`, `unappliedEnts`) is a configuration change (`IsConfEnt`), or two entries
past `applied` (`unappliedLogEnts`) are (`UnappliedConf`).

(2026-11-29, the upstream raft fix for campaigning in a stale configuration after losing the
commit index) The body scans `(applied, lastIndex]` (`r.raftLog.lastIndex()`), counting the conf
entries and recording the first one's index, stops at the second (`errBreak`), and answers
`count > 1 || count == 1 && first <= committed`. A leader appends a conf entry only after applying
every earlier one, so of two conf entries the first is committed even when this node's `committed`
is behind (lost in a crash), and campaigning in the configuration before it could elect a second
leader. With `DisableConfChangeValidation` it scans only to `committed` (the old answer); the field
is `false` (`ownRaftPhysCV`'s `HnoCCV`), so that branch is dead here. Until then the answer was
`∃ e ∈ unappliedEnts, IsConfEnt e`, the first disjunct of `UnappliedConf`.

(Until 2026-10-13: always `false`, from `ownRaftLog`'s `HnoConfChange`, the scope
assumption that no configuration change is ever requested. Reconfiguration stage D lets
conf-change entries into the log, and this is the real answer.)

The generated body returns `false` at once on an empty range (`lo >= hi`); otherwise it `scan`s
it, and `Panicf`s on an error other than `errBreak` (dead: `scan`'s only errors are the
callback's).

**Owns the receiver.** The method has a pointer receiver and reads `r.raftLog` through
it four times before anything else, so the triple takes `ownRaftPhys` (until 2026-09-19
it was stated on an unrelated `l : Loc` with no ownership of `r` at all; main's
notes/false-statements.md). `r.logger` is also read, but only on the `Panicf` path,
which is dead. -/
abbrev raft.hasUnappliedConfChanges.spec : Prop :=
  ∀ (c : CfgM) (r : Loc) (id : w64) (s : NState),
  -- no snapshot pending: `applied` is then at or above the compaction boundary, so
  -- `scan`'s range starts inside the log. With one pending `applied` may lie below the
  -- snapshot's index and `scan` would return `ErrCompacted` into the `Panicf` -- the
  -- reason `hup` tests `promotable` (which checks `hasNextOrInProgressSnapshot`)
  -- first. Added 2026-10-02.
  s.logst.snap = none →
  -- (D19i part 1) the floor at most `applied`, so `scan` from `applied + 1` finds the entries in
  -- the storage: `node.go` raises the floor to `applying` when the application's `Advance` is
  -- handed over, and `RawNode.Advance` moves `applied` up to it right after (`RNState.flw`)
  uint.Z s.logst.fl ≤ uint.Z s.logst.applied →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗ ownRaftPhysCV c c.voters r id s }}
    (App (Val (r @!! go.GoType.PointerType raft.ty @!! go!"hasUnappliedConfChanges"))
      (Val #()))
  {{ (b : Bool), RET #b; ownRaftPhysCV c c.voters r id s ∗
      ⌜b = true ↔ UnappliedConf s.logst⌝ }}

end spec

end EtcdGrove
end Perennial
