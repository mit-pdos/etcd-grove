/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, H7-dataB, 2026-12-09; not for landing on its own).** The first start's crash-mode open of an
existing backend file (the torn `haveWAL` path's `bootstrapBackend(cfg, true)`, `btfTornOpen.law`), on the data store's
side (ledger "the first start's torn open lend"):

* the open's mode `dataMdG` (the store's payload `dataKB g.o cl` at the store's `cl.IC`/`cl.Out`, `g.γfic`/`g.γfout`),
  on both the create and the torn path: (D10, H7-D10e 2026-12-09, ledger "D10") the payload's step and sync laws are
  the client's (`dataKBStep_holds`), so the torn path needs no mode of its own (the frozen payload `dataKBT`, its
  `dataTornMd` and the unstatable `btfTornIc.law` are deleted);
* the row's lend at `.first` (`dbKeepFS_lendC`, `dbKeepFS_ofFileC`): the settled file of a non-empty row (`dbKeepFS`,
  F2) as the crash-mode `Open` takes it;
* the rep glue `dataFirstOpenGlue`: the body at `.first` lends the file, its half of the claim and the payload to the
  open's update (`γdb` whole set to `(D0, D0)`, the open's constants `γdt` at `(0, D0)` split between the payload's tie
  and the body), and the commit moves it to `.opened` (the record pinned, the view at `.opened`, the one-shot `γk` shot
  at the inode); the abort puts the row back;
* `dataFirstOpen0`, `newFileM` at `dataMdG` from code's side (`dataFOpenIn`) and code's half of the claim, the
  rep-independent part (`dataOpen0K`, `DataRestartOpen.dataOpen0G` over any payload).

Code's inputs beyond `btfFx0`'s: the claim's coherence and a committed bound on its writes of `db` (`dataFPn`), the
the client's step and sync laws at `cl.IC`/`cl.Out` with their saved predicates at `g.γfic`/`g.γfout`, and `d.db = some D0` with
`D0 ≠ ∅` (`btfTornOpen.law`'s premise, SCAFFOLD.md). Defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRestartOpen

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProofMode Fs backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

/-! ## The row's file, lent at `.first` -/

/-! ## The modes and code's side -/

section modes
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]

/-- **Code's facts on its claim** (`dataOpenUpdG`'s `Pn`): coherent, and its writes of `db` below a committed bound
`n'` (so a crash keeping the committed prefix finds `db` as it is). -/
def dataFPn (J : Fs.Ino) (h : Fs.NamesH) : IProp GF :=
  iprop(⌜HistCoh h J (.only [go!"db"])⌝ ∗ ∃ n' : Nat, osCommitLb n' ∗ ⌜dbWritesBelow J h n'⌝)

instance dataFPn_persistent (J : Fs.Ino) (h : Fs.NamesH) : Persistent (dataFPn (GF := GF) J h) := by
  unfold dataFPn; infer_instance

/-! ## The rep glue: `.first` to `.opened` -/

end modes

end Robust
end EtcdGrove
end Perennial
