/- Lean-first (no Rocq counterpart).

`recv(c)`: sets the read deadline (`deadline_au`, with the end's read-deadline token `rdlTok`,
given back at whatever the deadline now is), then reads one frame on the end `s` of `cn` (`readFull`
of its 8-byte header, then of its body), for a reader that has read `R`. It returns `ok = true` with a
fresh `dec` on the body `bd` of a frame it read whole, at most `maxFrame` bytes (a longer length
ends the read, unread); whatever it returns, the reader has read `got` after `R`, and the `dec`'s
flag is `ok`; on a failure the `dec` is `dec{}`, its slice nil (empty). What the frame means is the protocol's: `recvTokL`'s laws give `protoPrefix P cn
(R ++ got)` (`recvTokL_proto`, `recvTokL_later`).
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
abbrev recv.spec : Prop :=
  ∀ (c : GoInterface) (cn : Nat) (s : Bool) (a : GoString) (P : Proto GF) (R : List w8)
    (rb : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗ net.isConn (GF := GF) c cn s a ∗ recvTokL (Gg := hG.goose_globalGS) cn s P R ∗
      rdlTok (Gg := hG.goose_globalGS) cn s rb }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.recv)) (Val #c))
  {{ (dv : EDec) (ok : Bool), RET (PairV #dv #ok); ∃ (got : List w8) (rb' : Bool),
      recvTokL (Gg := hG.goose_globalGS) cn s P (R ++ got) ∗ rdlTok (Gg := hG.goose_globalGS) cn s rb' ∗ ⌜dv.ok' = ok⌝ ∗
      (⌜ok = false⌝ ∗ dv.b' ↦* ([] : List w8) ∨ ∃ bd, ⌜ok = true ∧ got = frame bd ∧ bd.length ≤ maxFrame⌝ ∗ dv.b' ↦* bd) }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
