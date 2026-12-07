/- Lean-first (no Rocq counterpart).

`s.runOp(tx, w, op)`: `op` run in the open transaction `tx` (at the view `T`, writable iff `w`) (W3b; the
note's §E). For an operation the checker sends (`opOk w op`, within bbolt's limits `opFits op`) in a
transaction whose values are non-empty (`valsNE`: `Bucket.Get`'s margin reads an empty value back as nil):
the transaction moves to the view `T'` whose data is the model's `(applyA T.cur w op).1` (the base and the
kind unchanged; a read-only transaction unchanged, so it stays `TxView.ro`, which `snapshot` needs), and
the result is the model's `(applyA T.cur w op).2`, but a snapshot's, which may be `codeErr` (the
environment failed it). A writable transaction is held whole (its writes), a read-only one at any share
(a shared transaction's goroutines). The caller lends `levelTok 2` for a snapshot's database (B10),
given back, and a reader's token `srvRd s sn r` (its share of generation `sn`'s key token, lent from its
`srvShare` while it holds `s.mu`'s read lock: what lets a snapshot take the directory's whole call key, #88
7460858457), given back. The panics (a failed `CreateBucketIfNotExists`, `DeleteBucket` other than not-found, `Put`,
`Delete`) are unreachable under the premises. The margin: `opOk`'s kind and transaction-kind conjuncts
are not needed (the code answers `codeBad`, as the model).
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
abbrev server.runOp.spec : Prop :=
  ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [ThreadBoundLe GF (2 ^ 30 - 1)]
    [ReceiptBoundLe GF (2 ^ 63)] (s tx : Loc) (γ : bbolt.BoltName) (q : Qp) (T : bbolt.TxView) (w : Bool)
    (op : EOp) (sn : SrvNames) (r : Qp),
  opOk w op → opFits op → T.rw = w → (w = true → q = 1) → (w = false → T = bbolt.TxView.ro T.cur) →
  valsNE T.cur →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗
      srvSnap s ∗ bbolt.boltTx tx γ q T ∗
      levelTok 2 ∗ -- a snapshot's `sdb` level
      srvRd s sn r -- the caller's reader token
      }}
    (App (App (App (Val (s @!! go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.server.ty @!!
      go!"runOp")) (Val #tx)) (Val #w)) (Val #op))
  {{ (res : EResult), RET #res; levelTok 2 ∗ srvRd s sn r ∗ ∃ (T' : bbolt.TxView) (rA : ResA),
      bbolt.boltTx tx γ q T' ∗ resOwn (DFrac.own 1) res rA ∗
      ⌜T'.rw = w ∧ T'.base = T.base ∧ T'.cur = (applyA T.cur w op).1 ∧ (w = false → T' = T) ∧
        valsNE T'.cur ∧ (rA = (applyA T.cur w op).2 ∨ (op.Kind' = kSnapshot ∧ rA.code = cErr))⌝ }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
