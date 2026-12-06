/- Lean-first (no Rocq counterpart).

`s.snapshot(tx)`: `opSnapshot`'s result in the read-only transaction `tx` (at the snapshot `D`) (W3e).
Under `s.snapMu` (`srvSnap s`: its resource is the claim on `snap`): `Remove` and `OpenFile(O_EXCL)` of
`d.Dir/snap`, `tx.WriteTo(fileWriter{f})` (`Tx.WriteTo.spec`: the bytes are `boltImage` of `D`), `Close`,
`bolt.Open` of the file with etcd's options at the caller's holder `.caller false` (namespace `snapDbN`, level 2), `sdb.View` of
`hashRead` (B2 at `nc = false`), `DB.Close`, `Remove`. The result: `{Dump := dumpA D}` (what the model
answers), or `{Code := codeErr}` if the environment failed a step. The snapshot's database `sdb` is
read at level 2 (B10): the caller lends `levelTok 2`, given back. The caller also lends a reader's token
`srvRd s sn r` (its share of generation `sn`'s key token, from the `srvShare` of `s.mu`'s read lock), given
back: with `s.snapMu`'s resource it lets the snapshot borrow the directory's whole call key from `keyInv`,
which `Remove` of a directory at `snap` needs (`os.Remove.specDirS`; #88 7460858457). `Open`'s bounds are
instance premises, as in `Server.spec`.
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
abbrev server.snapshot.spec : Prop :=
  ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [ThreadBoundLe GF (2 ^ 30 - 1)]
    [ReceiptBoundLe GF (2 ^ 63)] (s tx : Loc) (γ : bbolt.BoltName) (q : Qp) (D : Data) (sn : SrvNames)
    (r : Qp),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗
      srvSnap s ∗ bbolt.boltTx tx γ q (bbolt.TxView.ro D) ∗
      levelTok 2 ∗ -- sdb's level (`Open`'s caller-chosen level 2)
      srvRd s sn r -- the caller's reader token
      }}
    (App (Val (s @!! go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.server.ty @!!
      go!"snapshot")) (Val #tx))
  {{ (res : EResult), RET #res; bbolt.boltTx tx γ q (bbolt.TxView.ro D) ∗ levelTok 2 ∗ srvRd s sn r ∗
      ∃ rA : ResA, resOwn (DFrac.own 1) res rA ∗ ⌜rA = { dump := dumpA D } ∨ rA = { code := cErr }⌝ }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
