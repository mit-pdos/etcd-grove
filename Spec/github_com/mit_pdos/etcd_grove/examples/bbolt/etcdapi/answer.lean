/- Lean-first (no Rocq counterpart).

`answer(c, code, rs)`: sends a transaction's answer, the frame of `encAns (.txn code rs)`, on the end `s`
of `cn` (`send`), for a writer that has written `W` and may write the frame after it (`□ P cn (W ++
frame …)`, the protocol `P` a parameter; the server's is `ansP`), given the frame's body shorter than
`2 ^ 63`, which `answer` knows once the body is encoded (#88 7455642414) (W3d). `send`'s result is dropped:
whatever it did, the writer has written a prefix of the frame.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.SrvDefs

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
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

/-- See the file header. -/
abbrev answer.spec : Prop :=
  ∀ (c : GoInterface) (cn : Nat) (s : Bool) (a : GoString) (P : Proto GF) (W : List w8) (code : w8)
    (rsl : GoSlice) (rs : List ResA) (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗
      net.isConn (GF := GF) c cn s a ∗ resultsOwn dq rsl rs ∗
      sendTok (Gg := hG.goose_globalGS) cn s P W ∗
      (⌜(encAns (Ans.txn code rs)).length < 2 ^ 63⌝ → □ P cn (W ++ frame (encAns (Ans.txn code rs)))) }}
    (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.answer)) (Val #c))
      (Val #code)) (Val #rsl))
  {{ RET #(); ∃ wr : List w8, resultsOwn dq rsl rs ∗ sendTok (Gg := hG.goose_globalGS) cn s P (W ++ wr) ∗
      ⌜wr <+: frame (encAns (Ans.txn code rs))⌝ }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
