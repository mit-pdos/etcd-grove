/-
`WriteTo` (the backend's `snapshot`, `backend.go`: the method its embedded `*bolt.Tx` promotes;
translated since S4b, 2026-11-18). `s.WriteTo(w)`: the snapshot's database written to `w` (bbolt's
`Tx.WriteTo`: two meta pages, then the data pages read from the database file). Until S4b the trust
boundary (D22 S-f, 2026-10-19, an axiom); now proved over bbolt's `Tx.WriteTo`
(`Proof/go_etcd_io/etcd/server/v3/storage/backend/snapshot__WriteTo.lean`). Lean-first (no Rocq
counterpart); the vocabulary is `InvSnapshot.lean`.

The pre: a share of the snapshot open over `D` (`snapOpenQ`, given back: it only reads the
transaction), (S4b) a writer whose dynamic type has no `ReadFrom` (`io.writerPlain`, bbolt's
`Tx.WriteTo`'s premise: `io.CopyN` then loops over `Write`; the merged snapshot's `*io.PipeWriter`
has it, `io.writerPlain_pipeWriter`) and the writer's contract (`writerOk w Wr`) at the bytes `bs₀` written so far. The
post: some bytes `bs` appended (`WriteTo` calls only `w.Write`), at least one `Write` call having
returned (D22 S-h, 2026-10-20: its first action is the first meta page's `Write`, the transaction's
`WriteFlag` being `0`, which etcd never sets), and, if the error is nil, `bs` a bbolt image of `D`
(`boltImage`: a file `fileHolds` accepts, so every entry of `D` within `bboltEntryMax`, as every
`Put` keeps it). The count it returns is not specified (the sender only logs it).

(#88, the fix of `SaveDBFrom`'s receipt) The share is `snapOpenLe … T`: the snapshot's read transaction's
txid at most `T` (named before the write, with `⧖ T`, by `snapOpenQ_le`), so the bytes' txid is at
most `T` (`boltImageLe`). With `⧖ T` that is their receipt, what the receiver's saved file needs; the
pipe's reader's contract carries `T` (`newSnapshotReaderCloser`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.SnapshotExact
public import Spec.io.CopyNIf
public import Proof.errors.ErrStr

@[expose] public section

set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.backend backend

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- `s.WriteTo(w)`: bytes appended to the writer, after at least one `Write` returned, an image of
the snapshot's data unless the error is non-nil. -/
abbrev backend.snapshot.WriteTo.spec : Prop :=
  ∀ (sp : Loc) (D : Data) (γ : GName) (q : Qp) (w : GoInterfaceOk)
    (Wr : Bool → List w8 → IProp GF) (c : Bool) (bs₀ : List w8) (T : Nat),
  io.writerPlain w →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      snapOpenLe sp D γ q T ∗ writerOk w Wr http.errStrOk ∗ Wr c bs₀ }}
    (App (Val (sp @!! go.GoType.PointerType snapshot.ty @!! go!"WriteTo")) (Val #(GoInterface.ok w)))
  {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
      ∃ bs : List w8, snapOpenLe sp D γ q T ∗ Wr true (bs₀ ++ bs) ∗
        ⌜err = GoInterface.nil → boltImage bs D ∧ boltImageLe bs T⌝ ∗ http.errStrOk err }}

/-- The maintenance RPC starts with an empty pipe. Before each Write the offered
prefix fits in the reserved size. If it reaches that size, it is already the image.
An error either leaves the writer strictly short or returns its failed-write state. -/
abbrev backend.snapshot.WriteTo.specExact (F : IProp GF := threadTokFrom 1) : Prop :=
  ∀ (sp : Loc) (D : Data) (γ : GName) (q : Qp) (T size : Nat) (w : GoInterfaceOk)
    (Wr : Bool → List w8 → IProp GF) (B : List w8 → List w8 → IProp GF),
  io.writerPlain w →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      measuredShare sp D γ q T size F ∗
      io.writerOkLeIf w size Wr B http.errStrOk
        (fun bs => bs.length = size → boltImage bs D ∧ boltImageLe bs T) ∗ Wr false [] }}
    (App (Val (sp @!! go.GoType.PointerType snapshot.ty @!! go!"WriteTo")) (Val #(GoInterface.ok w)))
  {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
      snapOpenLe sp D γ q T F ∗
        ((∃ bs : List w8, Wr true bs ∗
            ⌜err = GoInterface.nil ∧ boltImage bs D ∧ boltImageLe bs T ∧ bs.length = size⌝) ∨
          (⌜err ≠ GoInterface.nil⌝ ∗ http.errStrOk err ∗
            ((∃ bs : List w8, Wr true bs ∗ ⌜bs.length < size⌝) ∨
              (∃ out xs : List w8, B out xs ∗ ⌜out.length + xs.length ≤ size⌝)))) }}

end spec

end EtcdGrove
end Perennial
