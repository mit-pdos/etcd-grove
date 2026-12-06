/- Lean-first (no Rocq counterpart).

`send(c, b)`: writes the frame of `b` (`frame`: its length, 8 bytes little-endian, then its bytes)
on the end `s` of `cn`, for a writer that has written `W` (`sendTok`) and may write the frame after
it (`□ P cn (W ++ frame bs)`, the protocol `P` a parameter: `Proto.lean` instantiates it), after
setting the write deadline (`deadline_w_au`, from `sendTok_connIs`; its result is ignored). It
returns `true` only with the whole frame written (`Conn.Write.spec` with `write_acc`); whatever it
returns, the writer has written a prefix of it. No length premise: the header is `uint64(len(b))`,
the length `frame` writes (a body longer than `maxFrame` is the reader's to refuse, `recv`).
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
abbrev send.spec : Prop :=
  ∀ (c : GoInterface) (cn : Nat) (s : Bool) (a : GoString) (P : Proto GF) (W : List w8)
    (b : GoSlice) (bs : List w8) (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗ net.isConn (GF := GF) c cn s a ∗ b ↦*{dq} bs ∗
      sendTok (Gg := hG.goose_globalGS) cn s P W ∗ □ P cn (W ++ frame bs) }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.send)) (Val #c)) (Val #b))
  {{ (ok : Bool), RET #ok; ∃ w, b ↦*{dq} bs ∗ sendTok (Gg := hG.goose_globalGS) cn s P (W ++ w) ∗
      ⌜w <+: frame bs ∧ (ok = true → w = frame bs)⌝ }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
