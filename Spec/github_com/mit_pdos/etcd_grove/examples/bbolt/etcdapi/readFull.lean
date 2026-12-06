/- Lean-first (no Rocq counterpart).

`readFull(c, buf)` on the end `s` of the connection `cn` (`net.isConn`), whose reader has read `R`
under the protocol `P` (`recvTokL`, `GooseLang/Ext/Net/Proto.lean`): `c.Read`s into the rest of
`buf` until it is full or a read returns an error (`net.Conn.Read.spec` with the law `read_au`). It
returns `true` only with `buf` full of the bytes read (`got = bs'`; a last read that fills `buf` and
errs counts as full); whatever it returns, the reader has read `got` after `R`, and `buf` starts with
`got`. As `remote`'s `readFull.spec`, but the errors are not compared with `io.EOF` (their
variables come from `isPkgInit`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.WireBuf

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Net
open bbolt (Data BktData BoltEnt bktEnts)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [π : NetProtoGS]

/-- See the file header. -/
abbrev readFull.spec : Prop :=
  ∀ (c : GoInterface) (cn : Nat) (s : Bool) (a : GoString) (P : Proto GF) (R : List w8)
    (buf : GoSlice) (bs0 : List w8),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗ net.isConn (GF := GF) c cn s a ∗ buf ↦* bs0 ∗
      recvTokL (Gg := hG.goose_globalGS) cn s P R }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.readFull)) (Val #c)) (Val #buf))
  {{ (ok : Bool), RET #ok; ∃ (got bs' : List w8), recvTokL (Gg := hG.goose_globalGS) cn s P (R ++ got) ∗
      buf ↦* bs' ∗ ⌜bs'.length = bs0.length ∧ got <+: bs' ∧ (ok = true → got = bs')⌝ }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
