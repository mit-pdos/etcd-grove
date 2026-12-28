/-
**The backend's snapshot and the database files** (D22 S-f, 2026-10-19; `notes/decisions.md`,
"D22 S-f carried out"): the vocabulary of the snapshot path's trust boundary at etcd's backend,
beside bbolt's (`InvBbolt.lean`). Lean-first (no Rocq counterpart). Nothing here touches the
bbolt proofs (`Proof`/`Spec` under `go_etcd_io/bbolt`): bbolt-level facts are stated as specs or
axioms of etcd's backend (`backend.Snapshot`, `snapshot.WriteTo`) and of the file system
(`os.Rename`).

* `snapOpen sp D` (exclusive): the `*snapshot` `sp` (`backend.go`'s `snapshot`: bbolt's
  read transaction, with the goroutine that warns while it is open) that `backend.Snapshot()`
  returned is open, and its read transaction reads bbolt's committed data `D` (`WriteTo`, `Size`
  and `Close` read it). (D22 S-h, 2026-10-20) Fractional: `snapOpenQ sp D γ q`, a share `q` of the
  snapshot named `γ`; `WriteTo` and `Size` read at any share (the sender's goroutine streams while
  the sender reads the size), `Close` takes the whole (no read after it: bbolt's closed transaction
  has a nil `meta`, which `Size` dereferences). `snapOpen sp D` is the whole for some `γ`.
  (S4b, 2026-11-18: until then over an opaque persistent `snapRO`) A definition: the snapshot's
  fields (`snapAt`: its transaction `tx` of the database `γd`, its channels `stopc` and `donec` as
  broadcast channels, and the invariant `snapN` holding `stopc`'s close right until `Close`, which
  swaps it for the whole of `γ`), the share `q` of the ghost variable `γ` at `(tx, γd)` and the
  share `q` of bbolt's read transaction (`txLive tx γd q (TxView.ro D)`). At `HasLC.hasLC` (the
  broadcast channels'), as its clients are.
* `boltImage bs D` (bbolt's `boltImage`, session S4; until then an opaque `Prop`): the bytes `bs` are a bbolt database file whose data is `D`
  (what `Tx.WriteTo` writes: its two meta pages and its data pages; many byte strings encode one
  `D`, by their page layout and free list). A file holding such bytes holds `D` (`fileHolds`):
  that is the receiver's half of the round trip, the transport's (D22 S-i).
* (S5, 2026-11-18) The program's right to the backend file's directory entry, until then the opaque
  exclusive `pathOwn p`, is the claim on the name in the tree's shared mode, `bPath γ p`
  (`InvBbolt.lean`): `backend.New` gives it, naming the opened file; `os.Rename` onto `p` takes it.
  `fileHolds p D` (`InvBbolt.lean`) is the claim with the file holding `D`, `fileAt p D` the same
  with a file there (the server's received snapshots), `fileFree p` the claim with nothing there.
  Until S5 the server's snapshot path had its own abstract `srvFileHolds`, backed by no
  file-extension resource.
* `writerOk w Wr`: the `io.Writer` `w`'s contract, by its client's predicate `Wr c bs` of the bytes
  written so far, `c` whether a `Write` call has returned (D22 S-h, 2026-10-20: a pipe's writer
  learns at its first `Write`'s return that its reader has started, `Spec/io/Pipe.lean`):
  `Write(p)` appends some prefix of `p`'s bytes, returns their number, and all of them unless it
  returns an error (`io.Writer`'s documentation).
* `readerStreams r Φ` (D22 S-i): the right to read the `io.Reader` `r`, whose complete streams
  satisfy `Φ`: the reader's half of a byte stream, as `writerOk` is the writer's.
* `viewAt γ vd`: the batch lock's quarter of the readers' view (`batchGhostAt`'s), at a logical view
  the physical view `vd` is thin of (question 2, option (a), 2026-10-29), the witness the snapshot's
  axiom hands its caller's observation (`backend.Snapshot.spec`): it agrees with the clients' shares
  (`bView`, of which the server's batch-lock resource holds one), the physical view thin of theirs.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.DelKeys
public import Proof.io.SectionReader
public import Proof.errors.ErrStr
public import Perennial.Golang.Theory.Chan.Idioms.Broadcast

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace backend

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend

/-- **The bytes `bs` are a bbolt database file holding `D`** (see the file header; session S4: bbolt's
`boltImage`, what bbolt's proved `Tx.WriteTo` writes, until then opaque). -/
def boltImage [GooseExts] (bs : List w8) (D : Data) : Prop := bbolt.boltImage bs D

/-- **The txid of the committed state the bytes `bs` are an image of is at most `T`** (#88, the fix
of `SaveDBFrom`'s receipt): bbolt's `boltImageLe`, under the backend's name (as `boltImage`). A
snapshot's stream's bytes have their txid bounded by the bound its read transaction named before the
write (`snapOpenQ_le`, `snapshot.WriteTo`); with `⧖ T` it is their receipt
(`bbolt.boltImageRcpt_of_le`). -/
def boltImageLe [GooseExts] (bs : List w8) (T : Nat) : Prop := bbolt.boltImageLe bs T

section preds
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The file system lets `src` be renamed onto `dst`** (opaque, a named premise about the
program's environment, D19a's first kind; D22 receiver epochs, S8d, 2026-10-24): `os.Rename(src,
dst)` of a file the program holds onto an entry it owns fails for no reason of the environment
(I/O, permissions, a full disk). (S5, 2026-11-18) No spec gives its negation since `os.Rename` is
proved from the file model, which has no such error under `theFs`'s `FsNoErrAll`: the premise
`storage.snapOpensOk`'s conjunct is unused (until then `os.Rename`'s axiom gave `¬ renameOk src dst`
on an error). (KC-17, 2026-12-02) `True`: with `storage.OpenBackend`'s axiom gone, no axiom names it;
until then an opaque `Prop`. -/
def renameOk (_src _dst : GoString) : Prop := True

/-- **The `io.Writer` `w`'s contract** (persistent): `io.writerOk` (`Proof/io/SectionReader.lean`;
session S4 moved its body there, for bbolt's `Tx.WriteTo` and `io.CopyN`). -/
abbrev writerOk (w : GoInterfaceOk) (Wr : Bool → List w8 → IProp GF)
    (E : GoInterface → IProp GF := fun _ => iprop(True)) : IProp GF :=
  io.writerOk w Wr E

/-- **The right to read the stream of the `io.ReadCloser` `r`, whose complete streams satisfy
`Φ`** (opaque, exclusive; D22 S-i, 2026-10-19): `r` is read by one reader, and any byte string it
yields in full -- every byte its `Read`s return until one returns `io.EOF`, with no other error
before -- satisfies `Φ`; a reader may also stop early or see an error (then nothing is
promised). Its meaning is what the axioms that make and take it say: the merged snapshot's pipe
(`io.Pipe`, whose reader returns `io.EOF` only after its writer's `Close`, i.e. `CloseWithError(nil)`,
which `newSnapshotReaderCloser` calls only when `WriteTo` succeeded: S-h) makes it, with
`Φ bs := boltImage bs D`; the transport's `SendSnapshot` takes it (`netSnapBundle`). (F2b-2's chain,
2026-12-05, `notes/axiom-review/stream-read-errstr.md`) Every error its `Read`s return other than
`io.EOF` is `http.errStrOk` (its `Error()` returns, its tree is well formed): the pipe's reader
returns `ErrClosedPipe` (an `errors.New` error) or its writer's `CloseWithError` value, which that
axiom's premise asks `errStrOk` of; `snap.NewMessage`'s exact-size reader (`Message.fields`) adds
`ErrShortRead`/`ErrExpectEOF` (`*errors.errorString`s). `io.MultiReader` takes it so.
(#94 pinE, 2026-12-16) The error predicate is the parameter `E`, `http.errStrOk` by default (every maker
and taker above), so that `io.MultiReader`, which passes `r`'s errors on unchanged, states the same `E` of
its own reader's errors instead of claiming `errStrOk` itself. -/
opaque readerStreams (r : GoInterface) (Φ : List w8 → Prop)
    (E : GoInterface → IProp GF := http.errStrOk) : IProp GF

variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

-- (backend-snapshot B2) `viewAt` and `viewAtD` are in `InvBackend.lean` (the commit invariant's
-- registrations use them).

/-- The quarter with the deleted entries is the quarter. -/
theorem viewAtD_viewAt (γ : BNames) (P : BParams) (vd X : VData) :
    viewAtD (GF := GF) γ P vd X ⊢ viewAt γ vd := by
  unfold viewAtD viewAt
  iintro ⟨%L, Hq, -⟩
  iexists L; iexact Hq

/-- **`viewAt` agrees with the clients' shares** (review round 12, R12-3): the snapshot's physical
view is thin of the clients' view. -/
theorem viewAt_bView (γ : BNames) (vd vd' : VData) (q : Qp) :
    viewAt (GF := GF) γ vd ∗ bView γ q vd' ⊢ viewAt γ vd ∗ bView γ q vd' ∗ thinV γ vd vd' := by
  unfold viewAt bView bViewC viewQ
  iintro ⟨⟨%L, Hq, #Ht⟩, ⟨%c, Hv, Hc, Hl⟩⟩
  icombine Hq Hv gives %Heq
  obtain ⟨-, rfl⟩ := Heq
  iframe Hc Hl Hv
  isplitl [Hq]
  · iexists _; iframe Hq; iframe #
  iframe #

/-- **With nothing deletable, `viewAt` is the quarter at `vd` itself** (R12-3; D22's users never
compact). -/
theorem viewAt_noDel (γ : BNames) (vd : VData) :
    dlNoDel (GF := GF) γ ∗ viewAt γ vd ⊢ ghostVar γ.view (1 : Qp).half.half vd := by
  unfold viewAt viewQ
  iintro ⟨#Hf, %L, Hv, #Ht⟩
  ihave %Heq := thinV_exact γ vd L $$ [$Hf $Ht]
  subst Heq
  iexact Hv

end preds

/-! ## The snapshot (S4b, 2026-11-18) -/

section snap
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- The snapshot's invariant's namespace. -/
abbrev snapN : Namespace := bN.@"snap"

/-- **The snapshot `sp` named `γ`, of the read transaction `tx` of the database `γd`** (persistent;
see the file header): its fields, its channels `stopc` (`Close` closes it, the goroutine waits for
it) and `donec` (the goroutine closes it, `Close` waits for it), broadcasting nothing, and the
invariant keeping `stopc`'s close right until `Close`, which leaves the whole of `γ` in its place
(so a second `Close` would find none: it has no whole of `γ`). The caller chooses the resource `F` to recover with level 0
when the transaction closes. Existing callers deposit every higher level.
The gRPC handler keeps those levels outside the transaction. -/
def snapAt (sp : Loc) (γ : GName) (tx : Loc) (γd : DBNames)
    (F : IProp GF := threadTokFrom 1) : IProp GF :=
  iprop(∃ (sc dc : GoChan) (γsc γdc : ChanNames),
    structFieldRef snapshot go!"Tx" sp ↦□ tx ∗ structFieldRef snapshot go!"stopc" sp ↦□ sc ∗
    structFieldRef snapshot go!"donec" sp ↦□ dc ∗
    ownBroadcastChan sc γsc iprop(True) .Unknown ∗ ownBroadcastChan dc γdc iprop(True) .Unknown ∗
    inv snapN iprop((ownBroadcastChan sc γsc iprop(True) .Pending ∗ (F ∗ ⌜γd.lvl = 0⌝)) ∨ ghostVar γ 1 (tx, γd)))

instance snapAt_persistent (sp : Loc) (γ : GName) (tx : Loc) (γd : DBNames) (F : IProp GF) :
    Persistent (snapAt (GF := GF) sp γ tx γd F) := by
  unfold snapAt; infer_instance

/-- **A share `q` of the snapshot `sp` open over `D`** (see the file header). -/
def snapOpenQ (sp : Loc) (D : Data) (γ : GName) (q : Qp)
    (F : IProp GF := threadTokFrom 1) : IProp GF :=
  iprop(∃ (tx : Loc) (γd : DBNames), snapAt sp γ tx γd F ∗ ghostVar γ q (tx, γd) ∗
    txLive tx γd q (bbolt.TxView.ro D))

/-- **The snapshot `sp` is open over bbolt's committed data `D`** (exclusive; see the file
header): the whole of it. -/
def snapOpen (sp : Loc) (D : Data) : IProp GF := iprop(∃ γ : GName, snapOpenQ sp D γ 1)

/-- A share of a read transaction as two halves, both ways. -/
theorem txLive_split_half (tx : Loc) (γd : DBNames) (q : Qp) (T : bbolt.TxView) :
    txLive (GF := GF) tx γd q T ⊣⊢ txLive tx γd q.half T ∗ txLive tx γd q.half T := by
  conv => lhs; rw [← Qp.half_add_half q]
  exact (txLive_fractional tx γd T).fractional _ _

/-- A share of an open snapshot as two halves, both ways. -/
theorem snapOpenQ_half (sp : Loc) (D : Data) (γ : GName) (q : Qp)
    (F : IProp GF := threadTokFrom 1) :
    snapOpenQ (GF := GF) sp D γ q F ⊣⊢ snapOpenQ sp D γ q.half F ∗ snapOpenQ sp D γ q.half F := by
  unfold snapOpenQ
  constructor
  · iintro ⟨%tx, %γd, #Ha, Hg, Hl⟩
    icases (ghostVar_split_half (GF := GF) γ q (tx, γd)).1 $$ Hg with ⟨Hg1, Hg2⟩
    icases (txLive_split_half tx γd q _).1 $$ Hl with ⟨Hl1, Hl2⟩
    isplitl [Hg1 Hl1]
    · iexists tx, γd; iframe Ha Hg1 Hl1
    · iexists tx, γd; iframe Ha Hg2 Hl2
  · iintro ⟨⟨%tx, %γd, #Ha, Hg1, Hl1⟩, ⟨%tx', %γd', -, Hg2, Hl2⟩⟩
    ihave %Heq := ghostVar_agree γ (tx, γd) q.half (tx', γd') q.half $$ Hg1 Hg2
    cases Heq
    iexists tx, γd
    iframe Ha
    isplitl [Hg1 Hg2]
    · iapply (ghostVar_split_half (GF := GF) γ q (tx, γd)).2
      iframe Hg1 Hg2
    · iapply (txLive_split_half tx γd q _).2
      iframe Hl1 Hl2

/-- bbolt's `boltTxLe` at the program's file extension is persistent. -/
instance onFs_boltTxLe_persistent (tx : Loc) (γd : DBNames) (T : Nat) :
    Persistent (onFs (GF := GF) (bbolt.boltTxLe tx γd T)) := by
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · rw [onFs_none hfs]; infer_instance
  · rw [onFs_some hfs]; infer_instance

/-- **A share `q` of the snapshot `sp` open over `D`, whose read transaction's txid is at most `T`**
(#88, the fix of `SaveDBFrom`'s receipt): `snapOpenQ` with bbolt's `boltTxLe` of its transaction. What
`snapshot.WriteTo` takes, to bound the txid of the bytes it writes by `T` (`boltImageLe`), a bound
named, with its receipt, before the write (`snapOpenQ_le`). -/
def snapOpenLe (sp : Loc) (D : Data) (γ : GName) (q : Qp) (T : Nat)
    (F : IProp GF := threadTokFrom 1) : IProp GF :=
  iprop(∃ (tx : Loc) (γd : DBNames), snapAt sp γ tx γd F ∗ ghostVar γ q (tx, γd) ∗
    txLive tx γd q (bbolt.TxView.ro D) ∗ onFs (bbolt.boltTxLe tx γd T))

/-- **An open snapshot names a bound of its transaction's txid, with its receipt** (#88; bbolt's
`boltTx_le`). -/
theorem snapOpenQ_le (sp : Loc) (D : Data) (γ : GName) (q : Qp)
    (F : IProp GF := threadTokFrom 1) :
    snapOpenQ (GF := GF) sp D γ q F ⊢ ∃ T : Nat, ⧖ T ∗ snapOpenLe sp D γ q T F := by
  unfold snapOpenQ snapOpenLe
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [txLive, onFs_none hfs]
    iintro ⟨%tx, %γd, -, -, H⟩
    iexfalso; iexact H
  · simp only [txLive, onFs_some hfs]
    iintro ⟨%tx, %γd, #Ha, Hg, Hl⟩
    icases bbolt.boltTx_le tx γd q D $$ Hl with ⟨Hl, %T, #HT, #Hle⟩
    iexists T
    iframe HT
    iexists tx, γd
    iframe Ha Hg Hl Hle

/-- `snapOpenLe` is `snapOpenQ` with more. -/
theorem snapOpenLe_snapOpenQ (sp : Loc) (D : Data) (γ : GName) (q : Qp) (T : Nat)
    (F : IProp GF := threadTokFrom 1) :
    snapOpenLe (GF := GF) sp D γ q T F ⊢ snapOpenQ sp D γ q F := by
  unfold snapOpenQ snapOpenLe
  iintro ⟨%tx, %γd, #Ha, Hg, Hl, -⟩
  iexists tx, γd
  iframe Ha Hg Hl

end snap

end backend
end EtcdGrove
end Perennial
