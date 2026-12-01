-- The copy for the part `KvRaft/` of `RaftNoAx/Spec/go_etcd_io/raft/v3/raft__loadState.lean` (etc/copy-part.py; rerun it, do not edit).
/-
Port of `election_proof/spec_raft__loadState.v` (feb5c73d4).

Lean notes: Rocq's three chained updates `s <| term := … |> <| vote := … |> <| logst :=
… |>` are one `{ s with term := …, vote := …, logst := { s.logst with committed := … } }`
(the same value). The premise `a ≤ b ≤ c` is written `a ≤ b ∧ b ≤ c`.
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

/-- `r.loadState(hs)` restores a persisted `HardState`: `raftLog.committed`, `Term` and
`Vote`. It `Panicf`s unless `hs.Commit` lies in `[committed, lastIndex()]`, hence the
premise -- stated on the log's state `s.logst`, which `NState` records.

`loadState` does not touch the tracker. (Until 2026-09-25 the *log* had to be on loan,
because `ownRaftPhys` did not record its state.)

raft v3.7 (2026-10-15, stage R4): `hs` is a `*pb.HardState` read through its getters, the
caller's read-only `hsRO hp hs` (`newRaft` passes `InitialState`'s, after `IsEmptyHardState`
said it is not empty, so not `nil`). -/
abbrev raft.loadState.spec : Prop :=
  ∀ (cfg : GSet w64) (r : Loc) (id : w64) (s : NState) (hp : Loc) (hs : HardStateM),
  uint.Z s.logst.committed ≤ uint.Z hs.Commit' ∧ uint.Z hs.Commit' ≤ uint.Z (logLast s.logst) →
  -- the term does not move back (2026-10-10, `raft.wp_store_Term`); `newRaft` loads the
  -- persisted state into a struct at term `0`
  uint.Z s.term ≤ uint.Z hs.Term' →
  -- (2026-11-30, #66 tier 2, T2 stage 2: F2) not a leader: the term store under a leader would move
  -- `PrvalsOk`'s F2 (`newRaft`'s struct is a follower)
  s.role ≠ .leader →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗ ownRaftPhys cfg r id s ∗
      "#Hhs" ∷ hsRO hp hs }}
    (App (Val (r @!! go.GoType.PointerType raft.ty @!! go!"loadState")) (Val #hp))
  {{ RET #();
      ownRaftPhys cfg r id
        { s with term := hs.Term', vote := hs.Vote',
                 logst := { s.logst with committed := hs.Commit' } } }}

end spec

end EtcdGrove
end Perennial
