/- Lean-first (no Rocq counterpart).

`forEach(b)`: the entries of the bucket `b` (bucket `n` of the transaction `tx` at the view `T`, holding
`m`), by `ForEach` (W3b). Over any share `q` of the transaction (a shared transaction's goroutines hold
fractions): a fresh `[]Pair` of `bktEnts m` (key order), the transaction unchanged.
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
abbrev forEach.spec : Prop :=
  ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] (tx : Loc) (γ : bbolt.BoltName) (q : Qp)
    (T : bbolt.TxView) (b : Loc) (n : GoString) (m : BktData),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗
      bbolt.boltTx tx γ q T ∗ bbolt.boltBkt tx γ b n (T.gen n) ∗ ⌜T.cur.lookup n = some m⌝ }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.forEach)) (Val #b))
  {{ (sl : GoSlice), RET #sl; bbolt.boltTx tx γ q T ∗ pairsOwn (DFrac.own 1) sl (bktEnts m) }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
