/-
**The callees of `ReadAll`'s switch arms with no spec** (W3/W5 of `notes/wal-fsext-plan.md`, nineteenth
session; S/wal.go:523-596): hypotheses of `WAL.ReadAll.wp_proof`, over the unmarshalling `U`
(`WalUnmarshal`, `WalEncFold.lean`: `U.Ok Mr` is the round trip the fold needs) and the client's raft
messages `P` (`WalPbIn`), as `WalPbIn.MarshalEntLaw` is of `saveEntry`'s (the part cannot import the
main tree's raftpb/pbutil specs, plan §10; to discharge with the client instance at C6). Each is true
of the Go code: `MustUnmarshalEntry`/`MustUnmarshalState` (decoder.go:215-225) are
`pbutil.MustUnmarshal` into a fresh message, which panics only on bytes `proto.Unmarshal` rejects
(here: `U` decodes them), and the getters read the fields.

The hard state `ReadAll` builds is written after it is read (`state.Reset()` on the error arms), so
it is held through an owned predicate `HsO` (`WalHsOwn`), frozen into `P.hsIn` (persistent) only on
success, as `WalPbIn.ZeroLaw` freezes a fresh zero one. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Handle
public import Proof.go_etcd_io.etcd.server.v3.storage.WalEncFold
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbSnapshot

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open Fs WalEnc WalFs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **`MustUnmarshalEntry(d)` of bytes `U` decodes** (S/wal.go:525): a fresh entry holding the decoded
entry; the bytes are only read. -/
abbrev WalPbIn.UnmarshalEntLaw (P : WalPbIn GF) (U : WalUnmarshal) : Prop :=
  ∀ (d : GoSlice) (dq : DFrac) (bs : List w8) (e : EntryM), U.decEntry bs = some e →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ d ↦*{dq} bs }}
    (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.MustUnmarshalEntry)) (Val #d))
  {{ (l : Loc), RET #l; d ↦*{dq} bs ∗ P.entIn l e }}

/-- **`e.GetTerm()` of an entry** (S/wal.go:537, the error message's): its term. -/
abbrev WalPbIn.GetTermLaw (P : WalPbIn GF) : Prop :=
  ∀ (l : Loc) (e : EntryM),
  {{ P.entIn l e }}
    (App (Val (l @!! go.GoType.PointerType go_etcd_io.raft.v3.raftpb.Entry.ty @!! go!"GetTerm")) (Val #()))
  {{ RET #e.Term'; True }}

/-- **The hard states `ReadAll` owns** (see the file header): `HsO p h`, the `*raftpb.HardState` `p`
holds `h`, owned. A fresh zero one is owned (`zero`); `MustUnmarshalState` of bytes `U` decodes returns
one (`unmarshal`, S/wal.go:546), and so does `UnmarshalSnapDrop` of bytes `U.decDrop` decodes, with a nil
error (`unmarshalDrop`, R3-38: wal.go:999-1009 at the fork's `fc5c79be4`, `validSnapshotEntries`' and
`ReadAll`'s drop arms); `GetCommit` reads it (:579); `Reset` writes it (the error arms);
it freezes into `P.hsIn` (`freeze`); it is never nil (`notNull`: `ReadAll`'s `state` is `&raftpb.HardState{}`
or `MustUnmarshalState`'s `&s`). -/
structure WalHsOwn (P : WalPbIn GF) (U : WalUnmarshal) (HsO : Loc → HardStateM → IProp GF) : Prop where
  zero : ∀ p : Loc, p ↦ (zero_val go_etcd_io.raft.v3.raftpb.HardState) ⊢ HsO p hsZero
  unmarshal : ∀ (d : GoSlice) (dq : DFrac) (bs : List w8) (h : HardStateM), U.decState bs = some h →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ d ↦*{dq} bs }}
      (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.MustUnmarshalState)) (Val #d))
    {{ (p : Loc), RET #p; d ↦*{dq} bs ∗ HsO p h }}
  unmarshalDrop : ∀ (d : GoSlice) (dq : DFrac) (bs : List w8) (h : HardStateM), U.decDrop bs = some h →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ d ↦*{dq} bs }}
      (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.UnmarshalSnapDrop)) (Val #d))
    {{ (p : Loc), RET (PairV #p #(GoInterface.nil)); d ↦*{dq} bs ∗ HsO p h }}
  getCommit : ∀ (p : Loc) (h : HardStateM),
    {{ HsO p h }}
      (App (Val (p @!! go.GoType.PointerType go_etcd_io.raft.v3.raftpb.HardState.ty @!! go!"GetCommit"))
        (Val #()))
    {{ RET #h.Commit'; HsO p h }}
  reset : ∀ (p : Loc) (h : HardStateM),
    {{ HsO p h }}
      (App (Val (p @!! go.GoType.PointerType go_etcd_io.raft.v3.raftpb.HardState.ty @!! go!"Reset"))
        (Val #()))
    {{ RET #(); HsO p hsZero }}
  freeze : ∀ (p : Loc) (h : HardStateM) (E : CoPset), HsO p h ⊢ |={E}=> P.hsIn p h
  notNull : ∀ (p : Loc) (h : HardStateM), HsO p h ⊢ ⌜p ≠ null⌝

/-- **`proto.Clone(state).(*raftpb.HardState)`** (S/wal.go:648) of a non-nil hard state (`ReadAll`'s `state`
never is: `WalHsOwn.notNull`): a fresh hard state holding the same.
The package initializations in the laws' pres: ledger 2026-11-14, "the WAL's raftpb laws", item 1; the
non-nil premise: ledger 2026-11-22, "`WalPbIn.CloneHsLaw` narrowed to a non-nil source". -/
abbrev WalPbIn.CloneHsLaw (P : WalPbIn GF) : Prop :=
  ∀ (p : Loc) (h : HardStateM), p ≠ null →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ P.hsIn p h }}
    (App (Val (@! google_golang_org.protobuf.proto.Clone))
      (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.raft.v3.raftpb.HardState.ty) #p)))
  {{ (m : GoInterface), RET #m; ∃ p' : Loc,
      ⌜m = interface.mkOk (go.GoType.PointerType go_etcd_io.raft.v3.raftpb.HardState.ty) #p'⌝ ∗
      P.hsIn p' h }}

/-- **What the frozen source of `CloneStLaw` still does** (R3-38: a write-mode `ReadAll` clones `state`
twice, `w.state` and `w.drop`, and reads its commit between, wal.go:829-854 at the fork's `fc5c79be4`):
another `proto.Clone`, as `CloneStLaw`'s first (a fresh non-nil clone holding `h` that marshals to its
encoding), and `GetCommit`, `h`'s commit. Persistent. -/
def walStSrc (P : WalPbIn GF) (Mr : WalMarshal) (p : Loc) (h : HardStateM) : IProp GF :=
  iprop((□ ∀ Φ, isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto -∗
    (∀ p' : Loc, ⌜p' ≠ null⌝ -∗ P.hsIn p' h -∗ walStMarsh Mr p' h -∗
      Φ #(interface.mkOk (go.GoType.PointerType go_etcd_io.raft.v3.raftpb.HardState.ty) #p')) -∗
    WP (App (Val (@! google_golang_org.protobuf.proto.Clone))
      (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.raft.v3.raftpb.HardState.ty) #p))) {{ Φ }}) ∗
    □ ∀ Φ, Φ #h.Commit' -∗
      WP (App (Val (p @!! go.GoType.PointerType go_etcd_io.raft.v3.raftpb.HardState.ty @!! go!"GetCommit"))
        (Val #())) {{ Φ }})

instance walStSrc_persistent (P : WalPbIn GF) (Mr : WalMarshal) (p : Loc) (h : HardStateM) :
    Persistent (walStSrc P Mr p h) := by
  unfold walStSrc; infer_instance

/-- **`proto.Clone(state).(*raftpb.HardState)`** (S/wal.go:747, the torn-`Save` fix's `w.state`) of a hard
state `ReadAll` owns (`HsO`, canonical: a fresh zero one or `MustUnmarshalState` of a record's bytes):
the source frozen as it is (`ReadAll` returns it), and a fresh non-nil clone holding the same, which
marshals to the state's encoding (`walStMarsh`: `encodeState(w.state)` writes `Mr.encState`). A law of
`P`, `Mr` and `HsO` (the clone of a canonical owned state is canonical); P6, `CloneStLaw` item of
`notes/wal-p6-handoff.md`: `CloneHsLaw` gives only `P.hsIn`, which admits non-canonical contents. The
source can be cloned again and its commit read (`walStSrc`, R3-38: `w.drop`'s clone). -/
abbrev WalPbIn.CloneStLaw (P : WalPbIn GF) (Mr : WalMarshal) (HsO : Loc → HardStateM → IProp GF) : Prop :=
  ∀ (p : Loc) (h : HardStateM),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ HsO p h }}
    (App (Val (@! google_golang_org.protobuf.proto.Clone))
      (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.raft.v3.raftpb.HardState.ty) #p)))
  {{ (m : GoInterface), RET #m; ∃ p' : Loc,
      ⌜m = interface.mkOk (go.GoType.PointerType go_etcd_io.raft.v3.raftpb.HardState.ty) #p' ∧ p' ≠ null⌝ ∗
      P.hsIn p h ∗ P.hsIn p' h ∗ walStMarsh Mr p' h ∗ walStSrc P Mr p h }}

/-- **`U`'s snapshot decoder is coherent with protobuf-go** (a pure law of the client's `U`, as
`WalUnmarshal.Ok` ties it to the marshaller; to discharge with the client's codec at C6, as
`walSnapAt` ties `Mr.encSnap` to `snapEnc`): every `bs` it decodes as a snapshot of index and term
`s` is protobuf-go's encoding `snapEnc c` of a content `c` with valid unknown fields at both levels and
that index and term. Then `proto.Unmarshal` succeeds on `bs` and gives back `c` (`UnmarshalPb.spec`'s
D2). (Ledger 2026-11-14, "`MustUnmarshalMessage.specWalSnap`: `U` says nothing of protobuf-go".) -/
def WalEnc.WalUnmarshal.SnapCoh (U : WalUnmarshal) : Prop :=
  ∀ (bs : List w8) (s : w64 × w64), U.decSnap bs = some s →
    ∃ c : WalSnapC, (∀ p ∈ c.levels, ufWire p.1 p.2) ∧ bs = snapEnc c ∧
      (c.model.Index', c.model.Term') = s

/-- **`pbutil.MustUnmarshalMessage(&snap, d)` into a fresh `walpb.Snapshot`, of bytes `U` decodes**
(S/wal.go:568), `U` coherent with protobuf-go (`WalUnmarshal.SnapCoh`): the snapshot holds the
decoded index and term, read-only from then on. Proved:
`Proof/go_etcd_io/etcd/pkg/v3/pbutil/MustUnmarshalMessageWalSnap.lean`. -/
abbrev go_etcd_io.etcd.pkg.v3.pbutil.MustUnmarshalMessage.specWalSnap (U : WalUnmarshal) : Prop :=
  U.SnapCoh →
  ∀ (sp : Loc) (d : GoSlice) (dq : DFrac) (bs : List w8) (s : w64 × w64), U.decSnap bs = some s →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.pbutil ∗
      (sp ↦ (zero_val go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot) : IProp GF) ∗ d ↦*{dq} bs }}
    (App (App (Val (@! go_etcd_io.etcd.pkg.v3.pbutil.MustUnmarshalMessage))
      (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty) #sp)))
      (Val #d))
  {{ RET #(); d ↦*{dq} bs ∗ walSnapIdTerm sp s }}

/-- **`snap.GetTerm()`** (S/wal.go:573): the term (as `Snapshot.GetIndex.spec` the index). -/
abbrev go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetTerm.spec : Prop :=
  ∀ (sp : Loc) (s : w64 × w64),
  {{ walSnapIdTerm (GF := GF) sp s }}
    (App (Val (sp @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty @!! go!"GetTerm")) (Val #()))
  {{ RET #s.2; True }}

end spec

end EtcdGrove
end Perennial
