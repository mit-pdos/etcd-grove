/-
`snap.NewMessage(rs, rc, rcSize)` (`etcdserver/api/snap/message.go`): the merged
snapshot message of the raft message `rs` and the reader `rc` of `rcSize` bytes (D22 S-h, 2026-10-20;
an axiom until 2026-12-28, proved over its body since). Lean-first (no Rocq
counterpart); the vocabulary is `Proof/.../snap/Defs.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Net
public import Proof.go_etcd_io.raft.v3.InvPb
public import Proof.io.Defs
public import GeneratedProof.go_etcd_io.etcd.server.v3.etcdserver.api.snap

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI snap

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.snap.Assumptions]

/-- `snap.NewMessage(ml, rc, sz)` of a read-only raft message `ml` of a size below `2^47` (`msgSzC False`:
`proto.Size` reads it, its responses included) and a reader `rc` of at most `sz` bytes, in `image` once
all are read (`io.exactReader`), whose `Close` returns (`io.rcCloseOk`:
the message's `CloseWithError` and its wrapper's `Close` close it; sweep repairs 1, S1, 2026-11-08), of a
size `sz` in `[0, 2^62)`. `TotalSize` is `int64(proto.Size(ml)) + sz` (`message.go:45`): with both
bounds, between `0` and `2^47 + 2^62 < 2^63`, so neither `proto.Size`'s wrapping sum nor this one
overflows, and it is not negative (what `msgIs` says of it). Without the first, a message that repeats
one large entry makes it negative (until 2026-12-22, #102 item 12: `TestSnapNewMessageNegative`,
`examples/axiomcx/protosizewrap`; `notes/axiom-review/proto-size-wrap.md`). A
fresh `*snap.Message` `m` of `ml` and the exact-size reader `rd` it makes of `rc` (`msgIs`, read-only for
good), the right to read `rd`, whose complete streams are in `image` (`backend.readerStreams`: `rd` turns an
early `io.EOF` of `rc` into `ErrShortRead`), its `TotalSize` field
read-only at some value (`proto.Size(ml) + sz`, which the sender only logs), and its `closeC`, a
fresh channel of booleans (`msgCloseC`) whose receives carry nothing (`isChanBag` at `True`: the
transport's `CloseWithError` sends on it once, its success). -/
abbrev snap.NewMessage.spec : Prop :=
  ∀ (ml : Loc) (st : MsgSt) (rc : GoInterface) (sz : w64) (size : Nat) (image : List w8 → Prop),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.snap ∗
      msgOwn ml DFrac.discard st ∗ msgSzC False ml st ∗ io.exactReader rc size image ∗ io.rcCloseOk rc ∗
      ⌜sint.Z sz = size ∧ sint.Z sz < 2 ^ 62⌝ }}
    (App (App (App (Val (@! _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.NewMessage))
      (Val #ml)) (Val #rc)) (Val #sz))
  {{ (m : Loc), RET #m;
      ∃ rd : GoInterface, msgIs m ml rd ∗ backend.readerStreams rd image ∗
        ∃ (tsz : w64) (c : Loc) (γc : ChanNames),
          structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Message
            go!"TotalSize" m ↦□ tsz ∗
          msgCloseC m c ∗ isChanBag γc c (V := Bool) (fun _ => iprop(True)) }}

end spec

end EtcdGrove
end Perennial
